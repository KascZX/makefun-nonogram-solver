# Nonogram solver

A deterministic nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

The solver uses exact line propagation (forward/backward reachability) followed by depth-first search with a work budget. It reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`. It does not use the clock, randomness, network access, or files outside the input/output directories.

## Execution

The entry reads the grader's `/input` and `/output` paths directly. It reads no environment variables and has no local path override. To reproduce outside the grader, mount the practice set at `/input` and a writable directory at `/output`.

## License

MIT. See `LICENSE`.

## Practice result

On the kit's practice set:

- House baseline `line-guess 1.0.0`: **200,000 / 1,000,000**.
- This entry: **600,000 / 1,000,000**, strictly higher.
- `answered=10`, `passed=1`; it solves 6 of the 10 instances exactly.
- Two runs on Node 22.23.4 produced byte-identical output.
- The whole set took about **20 seconds** across two Node 22.23.4 runs (19.5 s and 20.1 s); the four 60–70 side puzzles alone took about **20 seconds** and dominate the run. Both are inside the 40-second test target and well inside the 60-second wall.

## Algorithm

1. Read each row and column clue.
2. Run exact line propagation from both directions until no cell changes; this is the same consistency rule the kit's line solver uses.
3. On every puzzle, run a full probe pass: for each unknown cell, try filled and empty, propagate both, and settle the cell when one side contradicts or both sides agree on a value.
4. For the remaining cells, use depth-first search with a deterministic work budget. Large puzzles branch on the cell in the row or column with the fewest unknown cells; smaller puzzles can also branch on a short list of complete line patterns. Every branch is propagated, and a contradiction backtracks.
5. If the budget ends before a puzzle is solved, write a valid partial grid (unknown cells as empty), so every instance is still answered in the required format.
