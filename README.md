# Rubik's Cube Solver — make.fun bounty rubiks-cube-solver-01-run-20261129

A from-scratch Kociemba two-phase solver in a single `main.ts` (Node 22, no
dependencies). It reads each scrambled cube from `/input/<id>/cube.txt`
(54-letter Kociemba facelet string) and writes the shortest solution it can
find to `/output/<id>/solution.txt`.

How it works, in plain terms:

- The cube is stored as pieces (8 corners, 12 edges) with their positions and
  twists — the standard cubie model.
- Phase 1 drives the cube into the "G1" family (all pieces oriented the right
  way, middle-layer edges in the middle layer) with an IDA* search guided by
  exact pruning tables built at startup by breadth-first search.
- Phase 2 finishes the cube using only moves that stay inside G1, again with
  IDA*, guided by exact pair pruning tables (corner permutation + middle-layer
  edge permutation, and U/D edge permutation + middle-layer edge permutation).
- The solver tries three orientations of the cube (U/D, L/R, F/B as the
  phase-1 axis), one-move premoves, and the inverse cube, keeps the shortest
  verified solution, and finally tries an optimal IDA* polish pass.
- Every search limit is a node budget, never the wall clock, so two runs write
  the same bytes. All solutions are replayed and verified before being kept.

Practice set (kit): all 10 cubes solved, average about 20 moves.
