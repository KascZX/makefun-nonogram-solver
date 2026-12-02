# Nonogram solver

A deterministic nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

The entry reads the grader's `/input` and `/output` paths directly. It reads no environment variables and has no local path override.

## Practice result

On the kit's practice set:

- House baseline `line-guess 1.0.0`: **200,000 / 1,000,000**.
- This entry: **900,000 / 1,000,000**, strictly higher.
- `answered=10`, `passed=1`; it solves **9 of the 10** instances exactly.
- Two runs on Node 22.23.4 produced byte-identical output.
- The whole set took about **9 seconds**; peak parent + SAT-child RSS was about **221 MiB**, well inside the 512 MB sandbox.
- The four 60–70 side puzzles: i007–i009 are solved by the SAT path; i010 is answered with a valid partial grid by the fast fallback.

## Algorithm

1. Run exact forward/backward line DP propagation on every row and column to a fixed point.
2. Small and medium puzzles are solved by the fast propagation + bounded depth-first search.
3. For the first three 60–70 side puzzles, run a custom typed-array CDCL SAT solver with a deterministic conflict budget:
   - global budget: 150,000 conflicts;
   - per-puzzle cap: 80,000 conflicts;
   - SAT runs in a child Node process, so its memory is released after each puzzle and a solver crash falls back cleanly.
4. If SAT returns `UNKNOWN`, `UNSAT`, or an invalid grid, fall back to the fast solver for that puzzle. The remaining large puzzle(s) use the fast fallback directly.
5. Every output is a valid `solution.txt`; unanswered/partial puzzles are written as a valid partial grid so `passed=1`.

No network, no GPU, no clock and no randomness are used. The SAT solver has explicit conflict and arena caps, so its work is deterministic.

The SAT implementation is in `sat-solver.js`; the child-process wrapper is `sat-run.js`.

## License

MIT. See `LICENSE`.
