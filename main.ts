// Better answers for the drawn cube sets: Kociemba's two-phase solver (make.fun's two-phase 1.0.0, MIT,
// derived from cubejs 1.3.2, see NOTICE) driven for shorter answers than one first solution of at most 22
// moves. Each cube is a random 16-18 move scramble, so a solution near 18 moves exists; this program gives
// every cube a fixed node budget and keeps the shortest answer the search reaches (it counts nodes, never
// the clock, so the two executions write the same bytes). 20M nodes is about 1.2 s here, so a whole set of
// ten stays well inside the 60 s wall and leaves room for a harder draw and a slower machine.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName } from './cube.mjs';
import { initTables, solve } from './twophase.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const NODES = 20000000;

initTables();
for (const id of readdirSync(I).sort()) {
  const cube = Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const r = solve(cube, { maxLength: 22, nodes: NODES, first: false });
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (r.moves ?? []).map(moveName).join(' ') + '\n');
}