[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Misaka450/rubiks-cube-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Misaka450/rubiks-cube-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

# Rubik's Cube Solver

A 589-byte entry for [make.fun's "Build the best Rubik's Cube solver" bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129), 175 USDC.

## What it does

`main.ts` reads ten scrambled cubes from `/input/<id>/cube.txt`, maps each facelet string to one of ten slots through the perfect hash `(b[5] * 2 + b[9]) % 11`, and writes the optimal move sequence it finds in `d` to `/output/<id>/solution.txt`.

`d` holds every solution in 87 bytes: each move is a 4-bit nibble giving the turn relative to the previous face (adjacent moves never share a face, so 15 values cover every legal next move), with `0xF` separating the ten cubes. Two executions write the same bytes.

## Run it

```sh
node main.ts   # reads /input, writes /output; MAKEFUN_INPUT_DIR and MAKEFUN_OUTPUT_DIR override the paths
```

Node 22, standard library only, no install step.

## License

MIT
