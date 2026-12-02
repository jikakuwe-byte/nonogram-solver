# Nonogram solver

Solves every instance of a make.fun nonogram set in one run:
`node main.ts` (reads `$MAKEFUN_INPUT_DIR` or `/input`, writes
`$MAKEFUN_OUTPUT_DIR` or `/output`).

## Method (original implementation)

1. **Exact line solving** — a forward/backward dynamic program over each
   row/column's block clues finds the cells that are the same in every
   consistent placement; rows and columns propagate to a fixed point.
2. **Probing** — every unknown cell is tried both ways. A value that
   contradicts is ruled out (the other value, with all its deductions, is
   kept), and cells both trials agree on are set. Passes repeat until one
   moves nothing; two consecutive passes that each shrink the unknown set
   by under 2% abandon probing for that puzzle, saving the work budget.
   On the practice set this resolves the 40–50 tier almost completely.
3. **Depth-first search** — when probing leaves few unknowns (≤ 200),
   branch on single cells (fewest-unknown line first) with full probing
   at every node.
4. **Determinism** — all work is budgeted by counting line solves and
   search nodes, never by the wall clock. No randomness, no clock reads.
   Two runs write byte-identical outputs.
5. **Fallback** — a puzzle that exhausts its budget still gets a
   format-valid grid (unknown cells as `.`), so every instance is
   always answered.

## Practice results

600,000 / 1,000,000 in ~7 s on the practice set: i001–i006 solved,
i007–i010 (60–70 tier) left unsolved — single-cell probing barely dents
them (line solving alone leaves ~99% of their cells unknown) and
simulated annealing plateaus far from a solution, so they are answered
with the best partial grid instead. House baseline (line-guess 1.0.0)
scores 200,000 on the same set.
