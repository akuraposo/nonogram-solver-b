# nonogram-solver-b

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/akuraposo/nonogram-solver-b/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/akuraposo/nonogram-solver-b/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in a single `main.ts` (Node 22, no dependencies): exact DP
line solving (forward/backward reachability over all placements of a line),
worklist probing (try each unknown cell both ways; a contradiction fixes the
opposite value), and count-guided backtracking (branch on the most
constrained line's most balanced cell, likelier value first). All work
budgets are by node/probe counts — no clock, no randomness — so two runs on
the same set write byte-identical solutions.

Local practice results (kit env + official checker): 6/10 instances solved,
score 600,000 (house baseline line-guess 1.0.0 scores 200,000). The four
60–70 puzzles resist line solving and single-cell probing; they are attempted
with a bounded search plus a probing checkpoint at node 500 and otherwise
left as valid-format partial grids so the run always finishes inside the
60 s wall.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
