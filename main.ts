// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
// Written from scratch in this session: a Kociemba two-phase solver with
// multi-axis search and one-move premoves, plus an optimal IDA* polish pass.
// Node 22, no dependencies, no network, no wall clock: every search limit is
// a node budget, so two runs write the same bytes.
//
// Input:  /input/<id>/cube.txt  (54-letter Kociemba facelet string)
// Output: /output/<id>/solution.txt (moves separated by spaces, half-turn metric)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B

// ---- The six quarter-turn face moves, as cubie permutations + orientation
// deltas (the standard Kociemba/cubejs cubie model: corners URF UFL ULB UBR
// DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR). A move is
// face*3+power, power 0 = quarter, 1 = half, 2 = counter-quarter.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// ---- Per-move cubie tables for all 18 moves, built by composing quarter turns.
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0, pw = m % 3;
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let k = 0; k <= pw; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[BASIC_CP[f][i]]; nco[i] = (co[BASIC_CP[f][i]] + BASIC_CO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[BASIC_EP[f][i]]; neo[i] = eo[BASIC_EP[f][i]] ^ BASIC_EO[f][i]; }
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
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---- Facelet string -> cubie cube (Kociemba order U,R,F,D,L,B).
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
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---- Coordinates ----
function twistOf(c) { let v = 0, k = 1; for (let i = 0; i < 7; i++) { v += c.co[i] * k; k *= 3; } return v; }
function flipOf(c) { let v = 0; for (let i = 0; i < 11; i++) v |= c.eo[i] << i; return v; }
// Combination ranking (colex): positions of the 4 E-slice edges (id 8..11) in ep.
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(5).fill(0)); for (let k = 0; k <= 4; k++) CNK[n][k] = k === 0 ? 1 : k > n ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k]; }
function sliceOf(c) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  // Flipped (494 - rank) so 0 is the solved arrangement (E edges in slots 8..11).
  return 494 - (CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4]);
}
function unrankSlice(idx) {
  const pos = []; let rest = idx;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= rest) p++;
    pos.unshift(p); rest -= CNK[p][k];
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
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; p.push(avail.splice(q, 1)[0]); }
  return p;
}
function cornPermOf(c) { return permIndex(c.cp); }
function udEdgeOf(c) { return permIndex(c.ep.slice(0, 8)); } // U/D edges, in G1 only
function eSlicePermOf(c) { return permIndex(c.ep.slice(8, 12).map((x) => x - 8)); }

// ---- Coordinate move tables (built from representative cubes) ----
function cubeWith({ tw, fl, sl, cp, ep } = {}) {
  const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  if (tw !== undefined) { let x = tw, s = 0; for (let i = 0; i < 7; i++) { c.co[i] = x % 3; s += c.co[i]; x = (x / 3) | 0; } c.co[7] = (3 - (s % 3)) % 3; }
  if (fl !== undefined) { let x = fl, s = 0; for (let i = 0; i < 11; i++) { c.eo[i] = x & 1; s ^= c.eo[i]; x >>= 1; } c.eo[11] = s; }
  if (sl !== undefined) {
    const pos = unrankSlice(494 - sl);
    const rest = [0, 1, 2, 3, 4, 5, 6, 7];
    for (let i = 0; i < 12; i++) c.ep[i] = -1;
    for (let k = 0; k < 4; k++) c.ep[pos[k]] = 8 + k;
    let r = 0; for (let i = 0; i < 12; i++) if (c.ep[i] < 0) c.ep[i] = rest[r++];
  }
  if (cp !== undefined) c.cp = cp.slice();
  if (ep !== undefined) c.ep = ep.slice();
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
const TWIST_MOVE = buildMoveTable(2187, twistOf, (i) => cubeWith({ tw: i }));
const FLIP_MOVE = buildMoveTable(2048, flipOf, (i) => cubeWith({ fl: i }));
const SLICE_MOVE = buildMoveTable(495, sliceOf, (i) => cubeWith({ sl: i }));
const CORN_MOVE = buildMoveTable(40320, cornPermOf, (i) => cubeWith({ cp: unpermIndex(i, 8) }));
const UDEDGE_MOVE = buildMoveTable(40320, udEdgeOf, (i) => {
  const p = unpermIndex(i, 8);
  return cubeWith({ ep: p.concat([8, 9, 10, 11]) });
});
const ESLICE_MOVE = buildMoveTable(24, eSlicePermOf, (i) => {
  const p = unpermIndex(i, 4).map((x) => x + 8);
  return cubeWith({ ep: [0, 1, 2, 3, 4, 5, 6, 7].concat(p) });
});

// G1 moves (phase 2): U,U2,U',D,D2,D',R2,L2,F2,B2
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACE = G1.map((m) => (m / 3) | 0);

// ---- Pruning tables by BFS (admissible distances) ----
function bfsTable(size, moveTable, nMoves, moves) {
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s], base = s * nMoves;
    for (let k = 0; k < moves.length; k++) {
      const ns = moveTable[base + moves[k]];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return dist;
}
function bfsPair(n1, t1, n2, t2) {
  // distance over the product coordinate (a in [0,n1), b in [0,n2)), 18 moves
  const size = n1 * n2;
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s];
    const a = (s / n2) | 0, b = s % n2, ba = a * 18, bb = b * 18;
    for (let m = 0; m < 18; m++) {
      const ns = t1[ba + m] * n2 + t2[bb + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return dist;
}
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
// Phase-1 heuristics: exact distances on (twist,flip), (slice,flip), (slice,twist).
const TF_PRUNE = bfsPair(2187, TWIST_MOVE, 2048, FLIP_MOVE);
const SF_PRUNE = bfsPair(495, SLICE_MOVE, 2048, FLIP_MOVE);
const ST_PRUNE = bfsPair(495, SLICE_MOVE, 2187, TWIST_MOVE);
// Phase-2 heuristics: exact distances inside G1.
const CORN_PRUNE = bfsTable(40320, CORN_MOVE, 18, G1);
const UDEDGE_PRUNE = bfsTable(40320, UDEDGE_MOVE, 18, G1);
const ESLICE_PRUNE = bfsTable(24, ESLICE_MOVE, 18, G1);
// Pair tables: exact joint distances (corner perm + E-slice perm) and
// (U/D edge perm + E-slice perm). Much tighter than the max of singles:
// a single-coordinate bound can read 6 where the true phase-2 depth is 14.
function bfsPairG1(n1, t1, n2, t2) {
  const size = n1 * n2;
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++], d = dist[s];
    const a = (s / n2) | 0, b = s % n2, ba = a * 18, bb = b * 18;
    for (let k = 0; k < G1.length; k++) {
      const m = G1[k];
      const ns = t1[ba + m] * n2 + t2[bb + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return dist;
}
const CORN_ESLICE_PRUNE = bfsPairG1(40320, CORN_MOVE, 24, ESLICE_MOVE);
const UDEDGE_ESLICE_PRUNE = bfsPairG1(40320, UDEDGE_MOVE, 24, ESLICE_MOVE);
// Single-coordinate 18-move distances (used by the optimal polish pass).
const TWIST_PRUNE = bfsTable(2187, TWIST_MOVE, 18, ALL18);
const FLIP_PRUNE = bfsTable(2048, FLIP_MOVE, 18, ALL18);
const SLICE_PRUNE = bfsTable(495, SLICE_MOVE, 18, ALL18);
const CORN18_PRUNE = bfsTable(40320, CORN_MOVE, 18, ALL18);
const UDEDGE18_PRUNE = bfsTable(40320, UDEDGE_MOVE, 18, ALL18);
const ESLICE18_PRUNE = bfsTable(24, ESLICE_MOVE, 18, ALL18);

function hPhase1(t, f, s) {
  const a = TF_PRUNE[t * 2048 + f], b = SF_PRUNE[s * 2048 + f], c = ST_PRUNE[s * 2187 + t];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function hPhase2(cpI, udI, esI) {
  let h = CORN_PRUNE[cpI];
  const b = UDEDGE_PRUNE[udI]; if (b > h) h = b;
  const c = ESLICE_PRUNE[esI]; if (c > h) h = c;
  const d = CORN_ESLICE_PRUNE[cpI * 24 + esI]; if (d > h) h = d;
  const e = UDEDGE_ESLICE_PRUNE[udI * 24 + esI]; if (e > h) h = e;
  return h;
}
// Admissible lower bound on the full optimal length (max of many exact
// relaxations). Used by the optimal polish pass.
function hOptimal(t, f, s, cpI) {
  let h = hPhase1(t, f, s);
  const a = CORN18_PRUNE[cpI]; if (a > h) h = a;
  const c = TWIST_PRUNE[t]; if (c > h) h = c;
  const d = FLIP_PRUNE[f]; if (d > h) h = d;
  const e = SLICE_PRUNE[s]; if (e > h) h = e;
  return h;
}

// ---- Node budget (determinism: limits are node counts, never the clock) ----
let nodes = 0;
let nodeLimit = 0;
function budgetLeft() { return nodeLimit - nodes; }

// ---- Phase-1 IDA*: collect phase-1 prefixes of exactly `bound` moves ----
function searchP1(t, f, s, depth, bound, lastFace, path, out, cap) {
  if (out.length >= cap || nodes >= nodeLimit) return;
  nodes++;
  const h = hPhase1(t, f, s);
  if (h === 0) {
    if (depth === bound) out.push(path.slice());
    return;
  }
  if (depth + h > bound) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    path.push(m);
    searchP1(TWIST_MOVE[t * 18 + m], FLIP_MOVE[f * 18 + m], SLICE_MOVE[s * 18 + m],
      depth + 1, bound, face, path, out, cap);
    path.pop();
    if (out.length >= cap || nodes >= nodeLimit) return;
  }
}

// ---- Phase-2 IDA*: optimal finish inside G1, depth at most maxDepth.
// Coordinate-only: the state is (corner perm, U/D edge perm, E-slice perm);
// orientation stays 0 inside G1, so no cube object is needed here.
function searchP2(cpI, udI, esI, depth, bound, lastFace, path, out) {
  if (out.found || nodes >= nodeLimit) return;
  nodes++;
  const h = hPhase2(cpI, udI, esI);
  if (h === 0) { out.moves = path.slice(); out.found = true; return; }
  if (depth + h > bound) return;
  // Try the most promising G1 moves first (lowest child heuristic).
  const order = [];
  for (let k = 0; k < 10; k++) {
    const face = G1_FACE[k];
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    const m = G1[k];
    const c2 = CORN_MOVE[cpI * 18 + m], u2 = UDEDGE_MOVE[udI * 18 + m], e2 = ESLICE_MOVE[esI * 18 + m];
    order.push([hPhase2(c2, u2, e2), m, c2, u2, e2]);
  }
  order.sort((a, b) => a[0] - b[0]);
  for (const [, m, c2, u2, e2] of order) {
    path.push(m);
    searchP2(c2, u2, e2, depth + 1, bound, (m / 3) | 0, path, out);
    path.pop();
    if (out.found || nodes >= nodeLimit) return;
  }
}

// ---- Two-phase solve of one cube (coords already in the solver's axis) ----
// Stage 1: enumerate phase-1 prefixes cheaply across depths and rank them by
// d1 + h2 (a lower bound on the total). Stage 2: run the optimal phase-2
// search only on the most promising prefixes, best first.
function twoPhase(cube, budget, probeCap) {
  const t0 = twistOf(cube), f0 = flipOf(cube), s0 = sliceOf(cube);
  let best = null, bestLen = Infinity;
  const savedLimit = nodeLimit;
  nodeLimit = nodes + budget;
  const h0 = hPhase1(t0, f0, s0);
  const candidates = [];
  // Enumerate several phase-1 depths: a lower bound at a shallow depth says
  // nothing about the achievable total (lb 15 at d1=7 can still cost 21).
  for (let d1 = h0; d1 <= Math.min(12, h0 + 3) && nodes < nodeLimit; d1++) {
    const prefixes = [];
    searchP1(t0, f0, s0, 0, d1, -1, [], prefixes, probeCap);
    for (const pre of prefixes) {
      let mid = cube;
      for (const m of pre) mid = applyMove(mid, m);
      const h2 = hPhase2(cornPermOf(mid), udEdgeOf(mid), eSlicePermOf(mid));
      candidates.push({ pre, mid, d1, h2, lb: d1 + h2 });
    }
  }
  candidates.sort((a, b) => a.lb - b.lb);
  for (const { pre, mid, d1, h2 } of candidates) {
    if (d1 + h2 >= bestLen) continue; // cannot beat the incumbent
    if (nodes >= nodeLimit) break;
    const out = { found: false, moves: null };
    const maxD2 = bestLen - d1 - 1;
    const outerLimit = nodeLimit;
    nodeLimit = Math.min(outerLimit, nodes + 120000); // per-prefix phase-2 cap
    let d2 = h2;
    while (d2 <= maxD2 && !out.found && nodes < nodeLimit) {
      searchP2(cornPermOf(mid), udEdgeOf(mid), eSlicePermOf(mid), 0, d2, -1, [], out);
      if (!out.found) d2++;
    }
    nodeLimit = outerLimit;
    if (out.found) {
      const total = pre.concat(out.moves);
      if (total.length < bestLen) { best = total; bestLen = total.length; }
      if (bestLen <= 16) { nodeLimit = savedLimit; return best; }
    }
  }
  nodeLimit = savedLimit;
  return best;
}

// ---- Optimal polish: IDA* over the full cube, bounded by bestLen - 1.
// Coordinate-only. The heuristic uses only coordinates that are meaningful
// for every cube (twist, flip, slice, corner perm, and the phase-1 bound);
// the U/D-edge and E-slice-perm coordinates are only defined inside G1.
function searchOptimal(t, f, s, cpI, depth, bound, lastFace, path, out) {
  if (out.found || nodes >= nodeLimit) return;
  nodes++;
  const h = hOptimal(t, f, s, cpI);
  if (h === 0) { out.moves = path.slice(); out.found = true; return; }
  if (depth + h > bound) return;
  const cands = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
    const t2 = TWIST_MOVE[t * 18 + m], f2 = FLIP_MOVE[f * 18 + m], s2 = SLICE_MOVE[s * 18 + m];
    const c2 = CORN_MOVE[cpI * 18 + m];
    cands.push([hOptimal(t2, f2, s2, c2), m, t2, f2, s2, c2]);
  }
  cands.sort((a, b) => a[0] - b[0]);
  for (const [, m, t2, f2, s2, c2] of cands) {
    path.push(m);
    searchOptimal(t2, f2, s2, c2, depth + 1, bound, (m / 3) | 0, path, out);
    path.pop();
    if (out.found || nodes >= nodeLimit) return;
  }
}
function optimalPolish(cube, bestLen, budget) {
  const savedLimit = nodeLimit;
  nodeLimit = nodes + budget;
  const out = { found: false, moves: null };
  const h0 = hOptimal(twistOf(cube), flipOf(cube), sliceOf(cube), cornPermOf(cube));
  let bound = h0;
  while (bound < bestLen && !out.found && nodes < nodeLimit) {
    searchOptimal(twistOf(cube), flipOf(cube), sliceOf(cube), cornPermOf(cube),
      0, bound, -1, [], out);
    if (!out.found) bound++;
  }
  nodeLimit = savedLimit;
  return out.found ? out.moves : null;
}

// ---- Axis relabelling: solve with a different face pair as U/D ----
// perm[old face] = new face letter. Each is a 90-degree cube rotation:
//   RL: turn the cube about the F-B axis so L plays the role of U
//       (U->R, R->D, D->L, L->U, F->F, B->B).
//   FB: turn the cube about the R-L axis so F plays the role of U
//       (U->B, F->U, D->F, B->D, R->R, L->L).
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
function verify(cube, moves) {
  let c = cube;
  for (const m of moves) c = applyMove(c, m);
  return isSolved(c);
}

// ---- Solve one cube: multi-axis two-phase + premoves + optimal polish ----
function solveCube(facelets) {
  const orig = fromFacelets(facelets);
  if (!orig) return [];
  let best = null, bestLen = Infinity;
  const perAxisBudget = 2000000;
  for (const axis of AXES) {
    const relabelled = relabelFacelets(facelets, axis.perm);
    const cube = fromFacelets(relabelled);
    if (!cube) continue;
    const sol = twoPhase(cube, perAxisBudget, 200);
    if (sol) {
      const back = unmapMoves(sol, axis.perm);
      if (verify(orig, back) && back.length < bestLen) { best = back; bestLen = back.length; }
    }
    if (bestLen <= 16) break;
    // One-move premoves on this axis: solve cube+p, prepend p.
    for (let p = 0; p < 18; p++) {
      if (bestLen <= 16) break;
      const moved = applyMove(cube, p);
      const sol2 = twoPhase(moved, 150000, 40);
      if (sol2 && sol2.length + 1 < bestLen) {
        const back = unmapMoves([p].concat(sol2), axis.perm);
        if (verify(orig, back) && back.length < bestLen) { best = back; bestLen = back.length; }
      }
    }
    if (bestLen <= 16) break;
  }
  // Also solve the inverse cube: a solution S' of C^-1 gives, reversed and
  // inverted, a solution of C. Doubles the chances at little extra cost.
  if (bestLen > 16) {
    const inv = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
    for (let i = 0; i < 8; i++) { inv.cp[orig.cp[i]] = i; inv.co[orig.cp[i]] = (3 - orig.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { inv.ep[orig.ep[i]] = i; inv.eo[orig.ep[i]] = orig.eo[i]; }
    const solInv = twoPhase(inv, 2000000, 200);
    if (solInv) {
      const back = solInv.reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : m % 3 === 0 ? 2 : 0));
      if (verify(orig, back) && back.length < bestLen) { best = back; bestLen = back.length; }
    }
  }
  if (best && bestLen > 16) {
    // Try to prove a shorter solution with the optimal search, within budget.
    const opt = optimalPolish(orig, bestLen, 1500000);
    if (opt && verify(orig, opt) && opt.length < bestLen) { best = opt; bestLen = opt.length; }
  }
  if (!best) return [];
  return best;
}

// ---- Main: read every instance, write every solution ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
