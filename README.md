[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/contact-nathanealphi/rubiks-cube-solver-01/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/contact-nathanealphi/rubiks-cube-solver-01/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

# Rubik's Cube Solver — make.fun bounty rubiks-cube-solver-01-run-20261129

A from-scratch Kociemba two-phase solver in a single `main.ts` (Node 22, no
dependencies). It reads each scrambled cube from `/input/<id>/cube.txt`
(54-letter Kociemba facelet string) and writes the shortest solution it can
find to `/output/<id>/solution.txt`.

How it works, in plain terms:

- The cube is stored as pieces (8 corners, 12 edges) with their positions and
  twists — the standard cubie model — and tracked during search as compact
  coordinates (twist, flip, slice, corner permutation, U/D edge order, slice
  edge order) updated incrementally through precomputed move tables.
- Phase 1 enumerates prefixes that land in the "G1" family (all pieces
  oriented the right way, middle-layer edges in the middle layer) by
  increasing depth, pruned by exact pruning tables built at startup by
  breadth-first search and by a full-cube lower bound on the total length.
- Each depth's G1 entries are finished in lower-bound order by a
  branch-and-bound phase-2 search (moves that stay inside G1, children ordered
  by an exact pair-table bound, typed-array transposition table), so the best
  solution tightens early and prunes the rest.
- The search runs on three orientations of the cube (U/D, L/R, F/B as the
  phase-1 axis) and on inverse cubes. Two extra stages follow: a NISS meet
  (G1 entries meet short sequences whose cubie lies in G1) and a one-break
  stage (enter G1, step out with one non-G1 move, re-enter), then a suffix
  re-solve shortens the tail with a bounded IDA* and a depth-5
  meet-in-the-middle table.
- Every search limit is a node budget, never the wall clock, so two runs write
  the same bytes. All solutions are replayed and verified before being kept.

Practice set (kit): all 10 cubes solved, average 19.5 moves, about 33 s of
the 60 s wall on a shared-CPU VM (score 663026 by the kit checker). A
held-out set of 10 cubes drawn with the kit generator's rules scores
705327 (average 18.6 moves, about 19 s).
