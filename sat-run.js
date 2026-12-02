'use strict';
const fs = require('node:fs');
const { solveSat } = require('./sat-solver.js');
const [inPath, outPath, maxConflictsArg, maxArenaArg] = process.argv.slice(2);
if (!inPath || !outPath) {
  console.error('usage: sat-run.js <puzzle.txt> <out.txt> [maxConflicts] [maxArenaInts]');
  process.exit(2);
}
const maxConflicts = Number(maxConflictsArg || 3000000);
const maxArenaInts = Number(maxArenaArg || (48 << 20));
const res = solveSat(fs.readFileSync(inPath, 'utf8'), { maxConflicts, maxArenaInts });
process.stderr.write(JSON.stringify({ ok: res.ok, status: res.status, stats: res.stats }) + '\n');
if (res.ok) {
  fs.writeFileSync(outPath, res.grid.join('\n') + '\n');
  process.exit(0);
}
process.exit(1);
