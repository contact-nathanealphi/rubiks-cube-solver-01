// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
// Written from scratch in this session. Node 22, no dependencies, no network,
// no wall clock: every search limit is a node budget, so two runs of the same
// input write the same bytes.
//
// Strategy, in plain terms: the cube is modelled as pieces (8 corners,
// 12 edges) with positions and twists, tracked during search as compact
// coordinates (twist, flip, slice, corner perm, U/D edge order, slice edge
// order) updated incrementally through precomputed move tables. The main
// engine is Kociemba's two-phase method run interleaved: phase-1 prefixes
// landing in the G1 family are enumerated by increasing depth, and each
// promising prefix is finished at once by a branch-and-bound phase-2 search
// (children ordered by an exact pruning-table bound, transposition table),
// so the incumbent tightens early and prunes the rest. The same search runs
// on three cube orientations, on inverse cubes, and after one-move premoves.
// Two extra stages break the two-phase mould: a NISS meet (phase-1 prefixes
// meet short sequences whose cubie lies in G1, joined by a phase-2 search to
// a target state) and a one-break stage (enter G1, a few G1 moves, one
// non-G1 move, re-enter G1, finish). A final suffix re-solve shortens the
// tail of the best solution with a bounded IDA* backed by exact pruning
// tables and a depth-5 meet-in-the-middle table. Every candidate solution
// is replayed and verified before it is kept.
//
// Input:  /input/<id>/cube.txt  (54-letter Kociemba facelet string)
// Output: /output/<id>/solution.txt (moves separated by spaces, HTM)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B

// ---- Cubie model -----------------------------------------------------------
// Corners in order URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF
// DL DB FR FL BL BR. A move is face*3+power (power 0 quarter, 1 half,
// 2 counter-quarter).
const QCP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const QCO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const QEP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const QEO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0, pw = m % 3;
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let k = 0; k <= pw; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[QCP[f][i]]; nco[i] = (co[QCP[f][i]] + QCO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[QEP[f][i]]; neo[i] = eo[QEP[f][i]] ^ QEO[f][i]; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  MCP.push(cp); MCO.push(co); MEP.push(ep); MEO.push(eo);
}
function applyMove(c, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const P = MCP[m], O = MCO[m], Q = MEP[m], R = MEO[m];
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[P[i]]; co[i] = (c.co[P[i]] + O[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[Q[i]]; eo[i] = c.eo[Q[i]] ^ R[i]; }
  return { cp, co, ep, eo };
}
function compose(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = A.eo[B.ep[i]] ^ B.eo[i]; }
  return { cp, co, ep, eo };
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
const SOLVED = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : m % 3 === 0 ? 2 : 0);
const inverseSeq = (seq) => seq.slice().reverse().map(invMove);
function mergeMoves(moves) {
  const out = [];
  for (const m of moves) {
    if (out.length && ((out[out.length - 1] / 3) | 0) === ((m / 3) | 0)) {
      const prev = out.pop();
      const pw = ((prev % 3 + 1) + (m % 3 + 1)) % 4;
      if (pw !== 0) out.push(((m / 3) | 0) * 3 + (pw - 1));
    } else out.push(m);
  }
  return out;
}
function verify(cube, moves) {
  let c = cube;
  for (const m of moves) c = applyMove(c, m);
  return isSolved(c);
}

// ---- Facelet string -> cubie cube (Kociemba order U,R,F,D,L,B) -------------
const FL = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FL = [
  [FL('U', 9), FL('R', 1), FL('F', 3)], [FL('U', 7), FL('F', 1), FL('L', 3)],
  [FL('U', 1), FL('L', 1), FL('B', 3)], [FL('U', 3), FL('B', 1), FL('R', 3)],
  [FL('D', 3), FL('F', 9), FL('R', 7)], [FL('D', 1), FL('L', 9), FL('F', 7)],
  [FL('D', 7), FL('B', 9), FL('L', 7)], [FL('D', 9), FL('R', 9), FL('B', 7)],
];
const EDGE_FL = [
  [FL('U', 6), FL('R', 2)], [FL('U', 8), FL('F', 2)], [FL('U', 4), FL('L', 2)], [FL('U', 2), FL('B', 2)],
  [FL('D', 6), FL('R', 8)], [FL('D', 2), FL('F', 8)], [FL('D', 4), FL('L', 8)], [FL('D', 8), FL('B', 8)],
  [FL('F', 6), FL('R', 4)], [FL('F', 4), FL('L', 6)], [FL('B', 6), FL('L', 4)], [FL('B', 4), FL('R', 6)],
];
const CORNER_COL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FL[i][ori]] !== 'U' && s[CORNER_FL[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FL[i][(ori + 1) % 3]], b = s[CORNER_FL[i][(ori + 2) % 3]];
    const j = CORNER_COL.findIndex((cc) => cc[0] === s[CORNER_FL[i][ori]] && cc[1] === a && cc[2] === b);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FL[i][0]], b = s[EDGE_FL[i][1]];
    let j = EDGE_COL.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---- Coordinates -----------------------------------------------------------
// twist (2187), flip (2048), slice (495), cp (40320), udOrd (40320),
// esOrd (24). Permutations of 8 are also kept packed (3 bits per entry);
// PACK2IDX maps a packed permutation to its Lehmer index in O(1).
function twistOf(c) { let v = 0, k = 1; for (let i = 0; i < 7; i++) { v += c.co[i] * k; k *= 3; } return v; }
function flipOf(c) { let v = 0; for (let i = 0; i < 11; i++) v |= c.eo[i] << i; return v; }
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(5).fill(0)); for (let k = 0; k <= 4; k++) CNK[n][k] = k === 0 ? 1 : k > n ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k]; }
function sliceOf(c) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  return 494 - (CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4]);
}
function unrankSlicePos(s) {
  let r = 494 - s;
  const pos = [];
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= r) p++;
    pos.unshift(p); r -= CNK[p][k];
  }
  return pos;
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permIndex(p) {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[p.length - 1 - i];
  }
  return idx;
}
function unpermIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; p.push(avail.splice(q, 1)[0]); }
  return p;
}
function udOrdOf(c) { const p = []; for (let i = 0; i < 12; i++) if (c.ep[i] < 8) p.push(c.ep[i]); return permIndex(p); }
function esOrdOf(c) { const p = []; for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) p.push(c.ep[i] - 8); return permIndex(p); }
function pack8(p) { let v = 0; for (let i = 0; i < 8; i++) v |= p[i] << (3 * i); return v; }
function udPackedOf(c) { let v = 0, j = 0; for (let i = 0; i < 12; i++) if (c.ep[i] < 8) { v |= c.ep[i] << (3 * j); j++; } return v; }
const UNP8 = new Uint32Array(40320);
const PACK2IDX = new Uint16Array(1 << 24).fill(0xffff);
for (let u = 0; u < 40320; u++) { const pk = pack8(unpermIndex(u, 8)); UNP8[u] = pk; PACK2IDX[pk] = u; }
// Half tables for a position permutation src (newfield[i] = oldfield[src[i]])
// on a packed 8-permutation, split into two 12-bit halves.
function halfTablesSrc(src) {
  const A = new Uint32Array(4096), B = new Uint32Array(4096);
  for (let x = 0; x < 4096; x++) {
    let a = 0, b = 0;
    for (let i = 0; i < 8; i++) {
      const s = src[i];
      if (s < 4) a |= ((x >> (3 * s)) & 7) << (3 * i);
      else b |= ((x >> (3 * (s - 4))) & 7) << (3 * i);
    }
    A[x] = a; B[x] = b;
  }
  return [A, B];
}
// Half tables for a value map val (newfield[i] = val[oldfield[i]]).
function halfTablesVal(val) {
  const A = new Uint32Array(4096), B = new Uint32Array(4096);
  for (let x = 0; x < 4096; x++) {
    let a = 0, b = 0;
    for (let i = 0; i < 4; i++) a |= val[(x >> (3 * i)) & 7] << (3 * i);
    for (let i = 4; i < 8; i++) b |= val[(x >> (3 * (i - 4))) & 7] << (3 * i);
    A[x] = a; B[x] = b;
  }
  return [A, B];
}
const applyHalf = (tab, p) => tab[0][p & 0xfff] | tab[1][p >> 12];

function cubeWith(o) {
  const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  if (o.tw !== undefined) { let x = o.tw, s = 0; for (let i = 0; i < 7; i++) { c.co[i] = x % 3; s += c.co[i]; x = (x / 3) | 0; } c.co[7] = (3 - (s % 3)) % 3; }
  if (o.fl !== undefined) { let x = o.fl, s = 0; for (let i = 0; i < 11; i++) { c.eo[i] = x & 1; s ^= c.eo[i]; x >>= 1; } c.eo[11] = s; }
  if (o.sl !== undefined) {
    const pos = unrankSlicePos(o.sl);
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let k = 0; k < 4; k++) c.ep[pos[k]] = 8 + k;
    let r = 0;
    for (let i = 0; i < 12; i++) if (c.ep[i] < 0) c.ep[i] = r++;
  }
  if (o.cp) c.cp = o.cp.slice();
  if (o.ep) c.ep = o.ep.slice();
  return c;
}
function buildMoveTable(n, coordFn, makeCube) {
  const t = new Uint16Array(n * 18);
  for (let i = 0; i < n; i++) {
    const c = makeCube(i);
    for (let m = 0; m < 18; m++) t[i * 18 + m] = coordFn(applyMove(c, m));
  }
  return t;
}
const TWIST_M = buildMoveTable(2187, twistOf, (i) => cubeWith({ tw: i }));
const FLIP_M = buildMoveTable(2048, flipOf, (i) => cubeWith({ fl: i }));
const SLICE_M = buildMoveTable(495, sliceOf, (i) => cubeWith({ sl: i }));
const ESLICE_M = buildMoveTable(24, (c) => permIndex(c.ep.slice(8, 12).map((x) => x - 8)), (i) => cubeWith({ ep: [0, 1, 2, 3, 4, 5, 6, 7].concat(unpermIndex(i, 4).map((x) => x + 8)) }));
// Corner-perm transitions via packed composition.
const CORN_M = new Uint16Array(40320 * 18);
for (let m = 0; m < 18; m++) {
  const tab = halfTablesSrc(MCP[m]);
  for (let i = 0; i < 40320; i++) CORN_M[i * 18 + m] = PACK2IDX[applyHalf(tab, UNP8[i])];
}
// U/D-edge-order transitions inside G1 (slice = 0) via packed composition.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const UDEDGE_M = new Uint16Array(40320 * 18);
for (const m of G1) {
  const tab = halfTablesSrc(MEP[m].slice(0, 8));
  for (let i = 0; i < 40320; i++) UDEDGE_M[i * 18 + m] = PACK2IDX[applyHalf(tab, UNP8[i])];
}
// udOrd transitions for arbitrary slice: a move permutes the U/D slots by a
// fixed signature depending on (slice, move); signatures are few, so each
// gets packed half tables. esOrd transitions likewise (24-entry tables).
const INVMEP = MEP.map((q) => { const inv = new Array(12); for (let i = 0; i < 12; i++) inv[q[i]] = i; return inv; });
const SIGTAB = [];
const SIGID = new Uint16Array(495 * 18);
const SETRANS = new Array(495 * 18);
{
  const cache = new Map();
  for (let s = 0; s < 495; s++) {
    const esPos = unrankSlicePos(s);
    const esSet = new Set(esPos);
    const udSlots = [];
    for (let i = 0; i < 12; i++) if (!esSet.has(i)) udSlots.push(i);
    for (let m = 0; m < 18; m++) {
      const newUD = udSlots.map((j) => INVMEP[m][j]).sort((a, b) => a - b);
      const sig = newUD.map((ns) => udSlots.indexOf(MEP[m][ns]));
      const key = sig.join(',');
      let id = cache.get(key);
      if (id === undefined) { id = SIGTAB.length; SIGTAB.push(halfTablesSrc(sig)); cache.set(key, id); }
      SIGID[s * 18 + m] = id;
      const newES = esPos.map((j) => INVMEP[m][j]).sort((a, b) => a - b);
      const sig4 = newES.map((ns) => esPos.indexOf(MEP[m][ns]));
      const t4 = new Uint8Array(24);
      for (let e = 0; e < 24; e++) { const p = unpermIndex(e, 4); t4[e] = permIndex(sig4.map((j) => p[j])); }
      SETRANS[s * 18 + m] = t4;
    }
  }
}
const UDA = new Array(495 * 18), UDB = new Array(495 * 18);
for (let i = 0; i < 495 * 18; i++) { const tab = SIGTAB[SIGID[i]]; UDA[i] = tab[0]; UDB[i] = tab[1]; }
const udNextPacked = (s, m, uPacked) => UDA[s * 18 + m][uPacked & 0xfff] | UDB[s * 18 + m][uPacked >> 12];

// ---- Pruning tables by BFS (exact distances on coordinate projections) -----
function bfsPair(n1, t1, n2, t2, moves) {
  const size = n1 * n2;
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s], a = (s / n2) | 0, b = s % n2, ba = a * 18, bb = b * 18;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const ns = t1[ba + m] * n2 + t2[bb + m];
      if (dist[ns] === 255) { dist[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return dist;
}
function bfsSingle(n, t, moves) {
  const dist = new Uint8Array(n).fill(255);
  dist[0] = 0;
  const q = new Int32Array(n);
  let qh = 0, qt = 0;
  q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s];
    for (let k = 0; k < moves.length; k++) {
      const ns = t[s * 18 + moves[k]];
      if (dist[ns] === 255) { dist[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return dist;
}
const TF_P = bfsPair(2187, TWIST_M, 2048, FLIP_M, ALL18);
const SF_P = bfsPair(495, SLICE_M, 2048, FLIP_M, ALL18);
const ST_P = bfsPair(495, SLICE_M, 2187, TWIST_M, ALL18);
const CP18_P = bfsSingle(40320, CORN_M, ALL18);
const SE_P = new Uint8Array(495 * 24).fill(255);
SE_P[0] = 0;
{
  const q = new Int32Array(495 * 24);
  let qh = 0, qt = 0;
  q[qt++] = 0;
  while (qh < qt) {
    const st = q[qh++], d = SE_P[st], s = (st / 24) | 0, e = st % 24;
    for (let m = 0; m < 18; m++) {
      const ns = SLICE_M[s * 18 + m] * 24 + SETRANS[s * 18 + m][e];
      if (SE_P[ns] === 255) { SE_P[ns] = d + 1; q[qt++] = ns; }
    }
  }
}
const CORN_ES = bfsPair(40320, CORN_M, 24, ESLICE_M, G1);
const UD_ES = bfsPair(40320, UDEDGE_M, 24, ESLICE_M, G1);

function h1(t, f, s) {
  const a = TF_P[t * 2048 + f], b = SF_P[s * 2048 + f], c = ST_P[s * 2187 + t];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
// The joint pair tables dominate the single-coordinate tables (a joint
// distance is never below either projection), so two lookups suffice.
function h2(cp, u, e) {
  const d = CORN_ES[cp * 24 + e], g = UD_ES[u * 24 + e];
  return d > g ? d : g;
}
function heurFull(t, f, s, cp, u, e) {
  let h = TF_P[t * 2048 + f];
  const a = SF_P[s * 2048 + f]; if (a > h) h = a;
  const b = ST_P[s * 2187 + t]; if (b > h) h = b;
  const c = CP18_P[cp]; if (c > h) h = c;
  const d = SE_P[s * 24 + e]; if (d > h) h = d;
  return h;
}
// Left-multiplication tables for the phase-2-to-target search.
const LCP = [], LU = [], LE = [];
for (const m of G1) {
  const im = invMove(m);
  const tabC = halfTablesVal(MCP[im]);
  const tabU = halfTablesVal(MEP[im].slice(0, 8));
  const tcp = new Uint16Array(40320), tu = new Uint16Array(40320), te = new Uint8Array(24);
  for (let i = 0; i < 40320; i++) {
    tcp[i] = PACK2IDX[applyHalf(tabC, UNP8[i])];
    tu[i] = PACK2IDX[applyHalf(tabU, UNP8[i])];
  }
  for (let e = 0; e < 24; e++) {
    const p = unpermIndex(e, 4);
    te[e] = permIndex(p.map((x) => MEP[im][x + 8] - 8));
  }
  LCP.push(tcp); LU.push(tu); LE.push(te);
}

// ---- Depth-5 meet-in-the-middle table --------------------------------------
const MITM = new Map();
function mitmSet(t, f, s, cp, u, e, val) {
  const ka = (t * 2048 + f) * 495 + s;
  let inner = MITM.get(ka);
  if (!inner) { inner = new Map(); MITM.set(ka, inner); }
  inner.set((cp * 40320 + u) * 24 + e, val);
}
function mitmGet(t, f, s, cp, u, e) {
  const inner = MITM.get((t * 2048 + f) * 495 + s);
  if (!inner) return -1;
  const v = inner.get((cp * 40320 + u) * 24 + e);
  return v === undefined ? -1 : v;
}
{
  let frontier = [{ t: 0, f: 0, s: 0, cp: 0, u: 0, e: 0, path: 0, last: -1 }];
  mitmSet(0, 0, 0, 0, 0, 0, 0);
  for (let d = 0; d < 5; d++) {
    const next = [];
    for (const st of frontier) {
      const uPacked = UNP8[st.u];
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (face === st.last) continue;
        if (st.last >= 0 && face === OPP[st.last] && face < st.last) continue;
        const t2 = TWIST_M[st.t * 18 + m], f2 = FLIP_M[st.f * 18 + m], s2 = SLICE_M[st.s * 18 + m], cp2 = CORN_M[st.cp * 18 + m];
        const u2 = PACK2IDX[udNextPacked(st.s, m, uPacked)], e2 = SETRANS[st.s * 18 + m][st.e];
        if (mitmGet(t2, f2, s2, cp2, u2, e2) >= 0) continue;
        const path = st.path + m * Math.pow(18, d);
        mitmSet(t2, f2, s2, cp2, u2, e2, path + (d + 1) * Math.pow(18, 5));
        next.push({ t: t2, f: f2, s: s2, cp: cp2, u: u2, e: e2, path, last: face });
      }
    }
    frontier = next;
  }
}
function mitmCompletion(val) {
  const len = Math.floor(val / Math.pow(18, 5));
  let code = val % Math.pow(18, 5);
  const path = [];
  for (let i = 0; i < len; i++) { path.push(code % 18); code = Math.floor(code / 18); }
  return path.reverse().map(invMove);
}

// ---- Node budgets (determinism: limits are node counts, never the clock) ---
let nodes = 0;

// ---- Phase-2 branch-and-bound (single pass, keeps best found) --------------
// Finds the shortest G1 solution of length <= maxLen2 the node cap allows.
// Children are tried in order of increasing heuristic so a solution surfaces
// early; the transposition table prunes states reached at an equal or
// smaller depth (an earlier visit searched with a bound no tighter).
const P2PATH = new Int32Array(24);
const SCR2 = [];
for (let d = 0; d < 24; d++) SCR2.push({ m: new Int32Array(10), h: new Int32Array(10), cp: new Int32Array(10), u: new Int32Array(10), e: new Int32Array(10) });
let p2Limit = 0, p2Cut = false;
// Open-addressing transposition table on typed arrays, generation-stamped
// so a fresh search costs O(1) to reset. Key packs (cp, u, e, lastFace).
const TT_CAP = 1 << 21, TT_MASK = TT_CAP - 1;
const ttKey = new Float64Array(TT_CAP);
const ttGen = new Int32Array(TT_CAP);
const ttDepth = new Int8Array(TT_CAP);
let ttCurGen = 0;
function ttNewSearch() {
  ttCurGen++;
  if (ttCurGen > 2000000000) { ttGen.fill(0); ttCurGen = 1; }
}
// Returns true when this state was already reached at an equal or smaller
// depth in this search (the earlier visit searched with a bound no tighter).
function ttPrune(cp, u, e, lastFace, depth) {
  const key = ((cp * 40320 + u) * 24 + e) * 7 + (lastFace + 1);
  let h = (Math.imul(cp * 40320 + u, 2654435761) ^ Math.imul(e * 7 + lastFace + 1, 974711)) & TT_MASK;
  for (;;) {
    if (ttGen[h] !== ttCurGen) { ttGen[h] = ttCurGen; ttKey[h] = key; ttDepth[h] = depth; return false; }
    if (ttKey[h] === key) {
      if (ttDepth[h] <= depth) return true;
      ttDepth[h] = depth;
      return false;
    }
    h = (h + 1) & TT_MASK;
  }
}
function dfs2B(cp, u, e, depth, lastFace, st) {
  if (nodes >= p2Limit) { p2Cut = true; return; }
  nodes++;
  if (cp === 0 && u === 0 && e === 0) {
    if (depth < st.bestLen) { st.bestLen = depth; st.moves = Array.from(P2PATH.slice(0, depth)); }
    return;
  }
  if (depth + h2(cp, u, e) >= st.bestLen) return;
  if (ttPrune(cp, u, e, lastFace, depth)) return;
  const sc = SCR2[depth];
  let n = 0;
  for (let k = 0; k < 10; k++) {
    const m = G1[k];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    const cp2 = CORN_M[cp * 18 + m], u2 = UDEDGE_M[u * 18 + m], e2 = ESLICE_M[e * 18 + m];
    const h = h2(cp2, u2, e2);
    if (depth + 1 + h >= st.bestLen) continue;
    sc.m[n] = m; sc.h[n] = h; sc.cp[n] = cp2; sc.u[n] = u2; sc.e[n] = e2; n++;
  }
  for (let i = 1; i < n; i++) {
    const hm = sc.h[i], mm = sc.m[i], cm = sc.cp[i], um = sc.u[i], em = sc.e[i];
    let j = i - 1;
    while (j >= 0 && sc.h[j] > hm) { sc.h[j + 1] = sc.h[j]; sc.m[j + 1] = sc.m[j]; sc.cp[j + 1] = sc.cp[j]; sc.u[j + 1] = sc.u[j]; sc.e[j + 1] = sc.e[j]; j--; }
    sc.h[j + 1] = hm; sc.m[j + 1] = mm; sc.cp[j + 1] = cm; sc.u[j + 1] = um; sc.e[j + 1] = em;
  }
  for (let i = 0; i < n; i++) {
    P2PATH[depth] = sc.m[i];
    dfs2B(sc.cp[i], sc.u[i], sc.e[i], depth + 1, (sc.m[i] / 3) | 0, st);
    if (p2Cut) return;
  }
}
function phase2Search(cp, u, e, maxLen2, cap) {
  if (h2(cp, u, e) > maxLen2) return null;
  p2Limit = nodes + cap;
  p2Cut = false;
  const st = { bestLen: maxLen2 + 1, moves: null };
  ttNewSearch();
  dfs2B(cp, u, e, 0, -1, st);
  return st.moves;
}
// Phase-2 branch-and-bound to a target G1 state (relative cube R = S^-1 * Q;
// a G1 move m on S sends R to m^-1 * R via the left-multiplication tables).
function dfs2TB(rcp, ru, re, depth, lastFace, st) {
  if (nodes >= p2Limit) { p2Cut = true; return; }
  nodes++;
  if (rcp === 0 && ru === 0 && re === 0) {
    if (depth < st.bestLen) { st.bestLen = depth; st.moves = Array.from(P2PATH.slice(0, depth)); }
    return;
  }
  if (depth + h2(rcp, ru, re) >= st.bestLen) return;
  if (ttPrune(rcp, ru, re, lastFace, depth)) return;
  const sc = SCR2[depth];
  let n = 0;
  for (let k = 0; k < 10; k++) {
    const m = G1[k];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    const cp2 = LCP[k][rcp], u2 = LU[k][ru], e2 = LE[k][re];
    const h = h2(cp2, u2, e2);
    if (depth + 1 + h >= st.bestLen) continue;
    sc.m[n] = m; sc.h[n] = h; sc.cp[n] = cp2; sc.u[n] = u2; sc.e[n] = e2; n++;
  }
  for (let i = 1; i < n; i++) {
    const hm = sc.h[i], mm = sc.m[i], cm = sc.cp[i], um = sc.u[i], em = sc.e[i];
    let j = i - 1;
    while (j >= 0 && sc.h[j] > hm) { sc.h[j + 1] = sc.h[j]; sc.m[j + 1] = sc.m[j]; sc.cp[j + 1] = sc.cp[j]; sc.u[j + 1] = sc.u[j]; sc.e[j + 1] = sc.e[j]; j--; }
    sc.h[j + 1] = hm; sc.m[j + 1] = mm; sc.cp[j + 1] = cm; sc.u[j + 1] = um; sc.e[j + 1] = em;
  }
  for (let i = 0; i < n; i++) {
    P2PATH[depth] = sc.m[i];
    dfs2TB(sc.cp[i], sc.u[i], sc.e[i], depth + 1, (sc.m[i] / 3) | 0, st);
    if (p2Cut) return;
  }
}
function phase2TargetSearch(rcp, ru, re, maxLen2, cap) {
  if (h2(rcp, ru, re) > maxLen2) return null;
  p2Limit = nodes + cap;
  p2Cut = false;
  const st = { bestLen: maxLen2 + 1, moves: null };
  ttNewSearch();
  dfs2TB(rcp, ru, re, 0, -1, st);
  return st.moves;
}

// ---- Phase-1 enumeration (incremental coordinates) -------------------------
const P1PATH = new Int32Array(20);
let p1Limit = 0, p1Cut = false;
function dfs1(t, f, s, cp, uPacked, e, depth, d1, lastFace, bound, leaf) {
  if (nodes >= p1Limit) { p1Cut = true; return; }
  nodes++;
  if (t === 0 && f === 0 && s === 0) {
    if (depth === d1) leaf(Array.from(P1PATH.slice(0, depth)), cp, PACK2IDX[uPacked], e, depth > 0 ? (P1PATH[depth - 1] / 3) | 0 : -1);
    return;
  }
  if (depth + h1(t, f, s) > d1) return;
  // heurFull lower-bounds the whole remaining solution from this state, so a
  // branch that cannot beat the incumbent total is pruned here, not at leaf.
  if (depth + heurFull(t, f, s, cp, PACK2IDX[uPacked], e) >= bound) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    P1PATH[depth] = m;
    dfs1(TWIST_M[t * 18 + m], FLIP_M[f * 18 + m], SLICE_M[s * 18 + m], CORN_M[cp * 18 + m],
      udNextPacked(s, m, uPacked), SETRANS[s * 18 + m][e], depth + 1, d1, face, bound, leaf);
    if (p1Cut) return;
  }
}
function coordsOf(c) {
  return { t: twistOf(c), f: flipOf(c), s: sliceOf(c), cp: permIndex(c.cp), uPacked: udPackedOf(c), e: esOrdOf(c) };
}
function midFromCoords(cp, u, e) {
  return {
    cp: unpermIndex(cp, 8), co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: unpermIndex(u, 8).concat(unpermIndex(e, 4).map((x) => x + 8)), eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
// Interleaved two-phase search: enumerate phase-1 prefixes by depth and
// finish each promising one immediately, so the incumbent tightens early.
// Promising mids are also collected (deduplicated) for the later stages.
function twoPhaseSearch(cube, best, bestLen, budget, opts) {
  const limit = nodes + budget;
  const c0 = coordsOf(cube);
  const h0 = h1(c0.t, c0.f, c0.s);
  const globalLB = heurFull(c0.t, c0.f, c0.s, c0.cp, PACK2IDX[c0.uPacked], c0.e);
  const candMap = new Map();
  const d1max = Math.min(17, h0 + (opts.d1extra ?? 10));
  for (let d1 = h0; d1 <= d1max; d1++) {
    if (nodes >= limit || bestLen <= globalLB) break;
    // Enumerate this depth's G1 entries first, then finish them in
    // lower-bound order: the best mids get the phase-2 budget first.
    const level = [];
    p1Cut = false;
    p1Limit = Math.min(limit, nodes + (opts.perDepthCap ?? 8000000));
    dfs1(c0.t, c0.f, c0.s, c0.cp, c0.uPacked, c0.e, 0, d1, -1, bestLen, (pre, cp, u, e, lastFace) => {
      const lb = d1 + h2(cp, u, e);
      if (lb >= bestLen) return;
      level.push({ pre, cp, u, e, d1, lb, lastFace });
      const key = (cp * 40320 + u) * 24 + e;
      let arr = candMap.get(key);
      if (!arr) { arr = []; candMap.set(key, arr); }
      if (!(arr.length && arr[0].d1 < d1) && !arr.some((x) => x.lastFace === lastFace) && arr.length < 2) {
        arr.push({ pre, cp, u, e, d1, lb, lastFace });
      }
    });
    level.sort((a, b) => a.lb - b.lb || a.cp - b.cp || a.u - b.u || a.e - b.e || a.lastFace - b.lastFace);
    for (let i = 0; i < level.length; i++) {
      const c = level[i];
      if (nodes >= limit || c.lb >= bestLen) break;
      const guarantee = !isFinite(bestLen);
      const maxLen2 = guarantee ? 20 : bestLen - d1;
      const cap = guarantee ? 6000000 : Math.min(500000, 80000 + 100000 * (bestLen - c.lb));
      const sol2 = phase2Search(c.cp, c.u, c.e, maxLen2, Math.min(cap, limit - nodes));
      if (sol2) {
        const total = mergeMoves(c.pre.concat(sol2));
        if (total.length < bestLen && verify(cube, total)) { best = total; bestLen = total.length; }
      }
    }
  }
  const cands = [];
  for (const arr of candMap.values()) for (const c of arr) { c.mid = midFromCoords(c.cp, c.u, c.e); cands.push(c); }
  cands.sort((a, b) => a.lb - b.lb || a.d1 - b.d1 || a.cp - b.cp || a.u - b.u || a.e - b.e || a.lastFace - b.lastFace);
  return { best, bestLen, cands };
}

// ---- NISS meet -------------------------------------------------------------
// Pool of short sequences q (length 2..6) whose cubie Q lies in G1, built
// once (it does not depend on the cube). A plain phase-2 finish from a mid
// M costs dist(M, I); a NISS finish costs dist(M, Q) + |q|, which wins when
// Q is cheap to realise with arbitrary moves but expensive in G1 moves.
const QPOOL = (() => {
  const poolMap = new Map();
  const visited = new Map(); // ka -> Set of kb
  const seen = (t, f, s, cp, u, e) => {
    const ka = (t * 2048 + f) * 495 + s;
    let inner = visited.get(ka);
    if (!inner) { inner = new Set(); visited.set(ka, inner); }
    const kb = (cp * 40320 + u) * 24 + e;
    if (inner.has(kb)) return true;
    inner.add(kb);
    return false;
  };
  let frontier = [{ t: 0, f: 0, s: 0, cp: 0, u: 0, e: 0, path: [] }];
  seen(0, 0, 0, 0, 0, 0);
  for (let d = 0; d < 6; d++) {
    const next = [];
    for (const st of frontier) {
      const uPacked = UNP8[st.u];
      const lastFace = st.path.length ? (st.path[st.path.length - 1] / 3) | 0 : -1;
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
        const t2 = TWIST_M[st.t * 18 + m], f2 = FLIP_M[st.f * 18 + m], s2 = SLICE_M[st.s * 18 + m], cp2 = CORN_M[st.cp * 18 + m];
        if (h1(t2, f2, s2) > 6 - (d + 1)) continue;
        const u2 = PACK2IDX[udNextPacked(st.s, m, uPacked)], e2 = SETRANS[st.s * 18 + m][st.e];
        if (seen(t2, f2, s2, cp2, u2, e2)) continue;
        const path = st.path.concat([m]);
        if (t2 === 0 && f2 === 0 && s2 === 0 && d + 1 >= 2 && d + 1 <= h2(cp2, u2, e2) + 2) {
          poolMap.set((cp2 * 40320 + u2) * 24 + e2, { seq: path, len: d + 1, cp: cp2, u: u2, e: e2, cubie: midFromCoords(cp2, u2, e2) });
        }
        next.push({ t: t2, f: f2, s: s2, cp: cp2, u: u2, e: e2, path });
      }
    }
    frontier = next;
  }
  return [...poolMap.values()]
    .sort((a, b) => (h2(b.cp, b.u, b.e) - b.len) - (h2(a.cp, a.u, a.e) - a.len) || a.len - b.len || a.cp - b.cp || a.u - b.u || a.e - b.e)
    .slice(0, 800);
})();
function nissStage(cube, cands, best, bestLen, budget) {
  const limit = nodes + budget;
  if (!QPOOL.length) return { best, bestLen };
  const pairs = [];
  for (const c of cands.slice(0, 150)) {
    if (nodes >= limit) break;
    const invMid = invertCube(c.mid);
    for (const Q of QPOOL) {
      nodes++;
      const rel = compose(invMid, Q.cubie);
      const rcp = permIndex(rel.cp), ru = permIndex(rel.ep.slice(0, 8)), re = permIndex(rel.ep.slice(8, 12).map((x) => x - 8));
      const lb = c.d1 + h2(rcp, ru, re) + Q.len;
      if (lb < bestLen) pairs.push({ c, Q, rcp, ru, re, lb });
    }
  }
  pairs.sort((a, b) => a.lb - b.lb || a.c.d1 - b.c.d1 || a.Q.len - b.Q.len || a.rcp - b.rcp || a.ru - b.ru || a.re - b.re);
  for (const p of pairs) {
    if (nodes >= limit) break;
    if (p.lb >= bestLen) break;
    const g = phase2TargetSearch(p.rcp, p.ru, p.re, bestLen - p.c.d1 - p.Q.len, Math.min(150000, limit - nodes));
    if (g) {
      const total = mergeMoves(p.c.pre.concat(g, inverseSeq(p.Q.seq)));
      if (total.length < bestLen && verify(cube, total)) { best = total; bestLen = total.length; }
    }
  }
  return { best, bestLen };
}

// ---- One-break stage -------------------------------------------------------
// From a promising mid: a few G1 moves, one non-G1 "break" move, then a
// short re-entry into G1 and a phase-2 finish.
const NON_G1 = [3, 5, 6, 8, 12, 14, 15, 17]; // R,R',F,F',L,L',B,B'
function g1Sequences(maxK) {
  const seqs = [[]];
  let cur = [[]];
  for (let k = 1; k <= maxK; k++) {
    const next = [];
    for (const seq of cur) {
      const lastFace = seq.length ? (seq[seq.length - 1] / 3) | 0 : -1;
      for (const m of G1) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
        next.push(seq.concat([m]));
      }
    }
    for (const s of next) seqs.push(s);
    cur = next;
  }
  return seqs;
}
function oneBreakStage(cube, cands, best, bestLen, budget) {
  const limit = nodes + budget;
  const pool = cands.slice(0, 30);
  const gseqs = g1Sequences(2);
  const combos = [];
  for (const c of pool) {
    if (nodes >= limit) break;
    for (const g of gseqs) {
      let Sg = c.mid;
      for (const m of g) Sg = applyMove(Sg, m);
      for (const b of NON_G1) {
        if (nodes >= limit) break;
        const Sp = applyMove(Sg, b);
        const co = coordsOf(Sp);
        const h1s = h1(co.t, co.f, co.s);
        const base = c.d1 + g.length + 1;
        if (base + h1s >= bestLen) continue;
        let bestMid2 = null, bestLb2 = Infinity, bestPre2 = null, bestD1p = 0;
        const comboLimit = Math.min(limit, nodes + 400);
        const h1max = Math.min(10, h1s + 4);
        for (let d1p = h1s; d1p <= h1max && nodes < comboLimit; d1p++) {
          if (base + d1p >= bestLen) break;
          p1Cut = false;
          p1Limit = comboLimit;
          dfs1(co.t, co.f, co.s, co.cp, co.uPacked, co.e, 0, d1p, -1, bestLen - base, (pre, cp, u, e) => {
            const lb2 = d1p + h2(cp, u, e);
            if (lb2 < bestLb2) { bestLb2 = lb2; bestMid2 = { cp, u, e }; bestPre2 = pre; bestD1p = d1p; }
          });
        }
        if (bestMid2) {
          const lb = base + bestLb2;
          if (lb < bestLen + 2) combos.push({ c, g, b, pre2: bestPre2, mid2: bestMid2, d1p: bestD1p, lb, base });
        }
      }
    }
  }
  combos.sort((a, b) => a.lb - b.lb || a.base - b.base || a.d1p - b.d1p);
  for (const cb of combos) {
    if (nodes >= limit) break;
    if (cb.lb >= bestLen + 2) break;
    const sol2 = phase2Search(cb.mid2.cp, cb.mid2.u, cb.mid2.e, bestLen - cb.base - cb.d1p, Math.min(120000, limit - nodes));
    if (sol2) {
      const total = mergeMoves(cb.c.pre.concat(cb.g, [cb.b], cb.pre2, sol2));
      if (total.length < bestLen && verify(cube, total)) { best = total; bestLen = total.length; }
    }
  }
  return { best, bestLen };
}

// ---- Suffix re-solve (bounded full-cube search on the tail) ----------------
const BBPATH = new Int32Array(40);
const SCRB = [];
for (let d = 0; d < 40; d++) SCRB.push({ m: new Int32Array(18), h: new Int32Array(18), t: new Int32Array(18), f: new Int32Array(18), s: new Int32Array(18), cp: new Int32Array(18), up: new Int32Array(18), e: new Int32Array(18) });
let bbLimit = 0, bbCut = false;
function dfsBB(t, f, s, cp, uPacked, e, depth, bound, lastFace, out) {
  if (out.found) return;
  if (nodes >= bbLimit) { bbCut = true; return; }
  nodes++;
  const u = PACK2IDX[uPacked];
  if (t === 0 && f === 0 && s === 0 && cp === 0 && u === 0 && e === 0) { out.moves = Array.from(BBPATH.slice(0, depth)); out.found = true; return; }
  const h = heurFull(t, f, s, cp, u, e);
  if (depth + h > bound) return;
  if (h <= 5) {
    const v = mitmGet(t, f, s, cp, u, e);
    if (v >= 0) {
      const comp = mitmCompletion(v);
      if (depth + comp.length <= bound) { out.moves = Array.from(BBPATH.slice(0, depth)).concat(comp); out.found = true; return; }
    }
  }
  const sc = SCRB[depth];
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    const t2 = TWIST_M[t * 18 + m], f2 = FLIP_M[f * 18 + m], s2 = SLICE_M[s * 18 + m], cp2 = CORN_M[cp * 18 + m];
    const up2 = udNextPacked(s, m, uPacked), e2 = SETRANS[s * 18 + m][e];
    const h2v = heurFull(t2, f2, s2, cp2, PACK2IDX[up2], e2);
    if (depth + 1 + h2v > bound) continue;
    sc.m[n] = m; sc.h[n] = h2v; sc.t[n] = t2; sc.f[n] = f2; sc.s[n] = s2; sc.cp[n] = cp2; sc.up[n] = up2; sc.e[n] = e2; n++;
  }
  for (let i = 1; i < n; i++) {
    const hm = sc.h[i], mm = sc.m[i], tm = sc.t[i], fm = sc.f[i], sm = sc.s[i], cm = sc.cp[i], um = sc.up[i], em = sc.e[i];
    let j = i - 1;
    while (j >= 0 && sc.h[j] > hm) { sc.h[j + 1] = sc.h[j]; sc.m[j + 1] = sc.m[j]; sc.t[j + 1] = sc.t[j]; sc.f[j + 1] = sc.f[j]; sc.s[j + 1] = sc.s[j]; sc.cp[j + 1] = sc.cp[j]; sc.up[j + 1] = sc.up[j]; sc.e[j + 1] = sc.e[j]; j--; }
    sc.h[j + 1] = hm; sc.m[j + 1] = mm; sc.t[j + 1] = tm; sc.f[j + 1] = fm; sc.s[j + 1] = sm; sc.cp[j + 1] = cm; sc.up[j + 1] = um; sc.e[j + 1] = em;
  }
  for (let i = 0; i < n; i++) {
    BBPATH[depth] = sc.m[i];
    dfsBB(sc.t[i], sc.f[i], sc.s[i], sc.cp[i], sc.up[i], sc.e[i], depth + 1, bound, (sc.m[i] / 3) | 0, out);
    if (out.found || bbCut) return;
  }
}
function bbSolve(cube, maxBound, budget) {
  const c0 = coordsOf(cube);
  const h0 = heurFull(c0.t, c0.f, c0.s, c0.cp, PACK2IDX[c0.uPacked], c0.e);
  if (h0 > maxBound) return null;
  bbLimit = nodes + budget;
  for (let bound = h0; bound <= maxBound; bound++) {
    bbCut = false;
    const out = { found: false, moves: null };
    dfsBB(c0.t, c0.f, c0.s, c0.cp, c0.uPacked, c0.e, 0, bound, -1, out);
    if (out.found) return out.moves;
    if (bbCut) return null;
  }
  return null;
}
function suffixStage(cube, best, bestLen, budget) {
  const limit = nodes + budget;
  let cur = best, curLen = bestLen;
  for (let pass = 0; pass < 4; pass++) {
    const states = [cube];
    let c = cube;
    for (const m of cur) { c = applyMove(c, m); states.push(c); }
    let improved = false;
    for (let i = curLen - 8; i >= Math.max(0, curLen - 15); i--) {
      if (nodes >= limit) break;
      const W = bbSolve(states[i], curLen - i - 1, Math.min(500000, limit - nodes));
      if (W) {
        const cand = mergeMoves(cur.slice(0, i).concat(W));
        if (cand.length < curLen && verify(cube, cand)) { cur = cand; curLen = cand.length; improved = true; break; }
      }
    }
    if (!improved) break;
  }
  return { best: cur, bestLen: curLen };
}

// ---- Axis relabelling ------------------------------------------------------
const AXES = [
  { name: 'UD', perm: [0, 1, 2, 3, 4, 5] },
  { name: 'RL', perm: [1, 3, 2, 4, 0, 5] },
  { name: 'FB', perm: [5, 1, 0, 2, 4, 3] },
];
function relabelFacelets(s, perm) {
  let out = '';
  for (const ch of s) out += FACES[perm[FACES.indexOf(ch)]];
  return out;
}
function unmapMoves(moves, perm) {
  const inv = new Array(6);
  for (let i = 0; i < 6; i++) inv[perm[i]] = i;
  return moves.map((m) => inv[(m / 3) | 0] * 3 + (m % 3));
}

// ---- Solve one cube --------------------------------------------------------
function solveCube(facelets) {
  const orig = fromFacelets(facelets);
  if (!orig) return [];
  if (isSolved(orig)) return [];
  let best = null, bestLen = Infinity;

  const ud = twoPhaseSearch(orig, best, bestLen, 4000000, { d1extra: 9, perDepthCap: 3000000, p2cap: 300000 });
  best = ud.best; bestLen = ud.bestLen;
  const udCands = ud.cands;

  if (bestLen > 16) {
    const inv = twoPhaseSearch(invertCube(orig), null, bestLen, 1500000, { d1extra: 8, perDepthCap: 2000000, p2cap: 250000 });
    if (inv.best && inv.bestLen < bestLen) {
      const cand = mergeMoves(inverseSeq(inv.best));
      if (cand.length < bestLen && verify(orig, cand)) { best = cand; bestLen = cand.length; }
    }
  }

  for (let ai = 1; ai < AXES.length && bestLen > 16; ai++) {
    const axis = AXES[ai];
    const cubeA = fromFacelets(relabelFacelets(facelets, axis.perm));
    if (!cubeA) continue;
    const r = twoPhaseSearch(cubeA, null, bestLen, 1200000, { d1extra: 8, perDepthCap: 1600000, p2cap: 220000 });
    if (r.best && r.bestLen < bestLen) {
      const cand = mergeMoves(unmapMoves(r.best, axis.perm));
      if (cand.length < bestLen && verify(orig, cand)) { best = cand; bestLen = cand.length; }
    }
    if (bestLen > 16) {
      const ri = twoPhaseSearch(invertCube(cubeA), null, bestLen, 800000, { d1extra: 7, perDepthCap: 1200000, p2cap: 200000 });
      if (ri.best && ri.bestLen < bestLen) {
        const cand = mergeMoves(unmapMoves(inverseSeq(ri.best), axis.perm));
        if (cand.length < bestLen && verify(orig, cand)) { best = cand; bestLen = cand.length; }
      }
    }
  }

  if (bestLen >= 22) {
    for (let p = 0; p < 18 && bestLen > 16; p++) {
      const moved = applyMove(orig, p);
      const r = twoPhaseSearch(moved, null, bestLen - 1, 700000, { d1extra: 6, perDepthCap: 700000, p2cap: 100000 });
      if (r.best) {
        const cand = mergeMoves([p].concat(r.best));
        if (cand.length < bestLen && verify(orig, cand)) { best = cand; bestLen = cand.length; }
      }
    }
  }

  if (bestLen > 16 && udCands.length) {
    const r = nissStage(orig, udCands, best, bestLen, 500000);
    best = r.best; bestLen = r.bestLen;
  }
  if (bestLen > 16 && udCands.length) {
    const r = oneBreakStage(orig, udCands, best, bestLen, 500000);
    best = r.best; bestLen = r.bestLen;
  }
  if (best && bestLen > 15) {
    const r = suffixStage(orig, best, bestLen, 400000);
    best = r.best; bestLen = r.bestLen;
  }

  if (!best) {
    const c0 = coordsOf(orig);
    const h0 = h1(c0.t, c0.f, c0.s);
    outer:
    for (let d1 = h0; d1 <= 16; d1++) {
      p1Cut = false;
      p1Limit = nodes + 10000000;
      let found = null;
      dfs1(c0.t, c0.f, c0.s, c0.cp, c0.uPacked, c0.e, 0, d1, -1, Infinity, (pre, cp, u, e) => {
        if (found) return;
        const sol2 = phase2Search(cp, u, e, 20, 6000000);
        if (sol2) {
          const total = mergeMoves(pre.concat(sol2));
          if (verify(orig, total)) found = total;
        }
      });
      if (found) { best = found; break outer; }
    }
  }
  return best ?? [];
}

// ---- Main: read every instance, write every solution -----------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT_DIR).sort()) {
  const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(facelets);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
