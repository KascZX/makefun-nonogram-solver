// Deterministic nonogram solver: exact line propagation plus depth-first search.
// The program reads /input/<id>/puzzle.txt and writes /output/<id>/solution.txt.
// It never reads the clock and never uses randomness, so two runs produce identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const CONTRADICTION = -1;
const STUCK = 0;
const SOLVED = 1;
const BUDGET = 2;

const COUNT_CAP = 1e12;
const BOT_DIR = dirname(fileURLToPath(import.meta.url));

function parseClue(text) {
  const t = text.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function readPuzzle(text) {
  const lines = text.replace(/\r/g, '').trim().split('\n');
  const head = lines[0].trim().split(/\s+/).map(Number);
  const W = head[0];
  const H = head[1];
  const rows = lines.slice(1, 1 + H).map(parseClue);
  const cols = lines.slice(1 + H, 1 + H + W).map(parseClue);
  return { W, H, rows, cols };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) {
      run++;
    } else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function verify(puzzle, grid) {
  const { W, H, rows, cols } = puzzle;
  const max = Math.max(W, H);
  const buf = new Uint8Array(max);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
    if (!sameClue(lineClue(buf.subarray(0, W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    if (!sameClue(lineClue(buf.subarray(0, H)), cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

class LineEngine {
  constructor(maxL, maxK) {
    this.maxL = maxL;
    this.maxK = maxK;
    this.emptyBefore = new Int32Array(maxL + 1);
    this.filledBefore = new Int32Array(maxL + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.cnt = new Float64Array((maxK + 1) * (maxL + 1));
    this.fillMark = new Int16Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.tmpLine = new Uint8Array(maxL);
  }

  prefix(line, L) {
    this.emptyBefore[0] = 0;
    this.filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      this.emptyBefore[i + 1] = this.emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      this.filledBefore[i + 1] = this.filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
  }

  // Exact line solver: writes every cell the line's arrangements force, or returns false.
  solve(line, clue, out) {
    const L = line.length;
    const k = clue.length;

    let unknown = 0;
    for (let c = 0; c < L; c++) if (line[c] === UNKNOWN) unknown++;
    if (unknown === 0) {
      out.set(line.subarray(0, L));
      return sameClue(lineClue(line.subarray(0, L)), clue);
    }

    if (k === 0) {
      for (let c = 0; c < L; c++) {
        if (line[c] === FILLED) return false;
        out[c] = EMPTY;
      }
      return true;
    }

    let sum = 0;
    for (let j = 0; j < k; j++) sum += clue[j];
    if (sum + (k - 1) > L) return false;
    if (sum + (k - 1) === L) {
      let pos = 0;
      for (let j = 0; j < k; j++) {
        if (j > 0) {
          if (line[pos] === FILLED) return false;
          out[pos] = EMPTY;
          pos++;
        }
        const len = clue[j];
        for (let t = 0; t < len; t++, pos++) {
          if (line[pos] === EMPTY) return false;
          out[pos] = FILLED;
        }
      }
      while (pos < L) {
        if (line[pos] === FILLED) return false;
        out[pos] = EMPTY;
        pos++;
      }
      return true;
    }

    this.prefix(line, L);
    const emptyBefore = this.emptyBefore;
    const filledBefore = this.filledBefore;
    const noEmpty = (a, b) => emptyBefore[b] === emptyBefore[a];
    const noFilled = (a, b) => filledBefore[b] === filledBefore[a];

    const W1 = L + 1;
    const fwd = this.fwd;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = base - W1;
      fwd[base] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) {
            ok = fwd[s] === 1;
          } else {
            ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    const W2 = L + 2;
    const bwd = this.bwd;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = base + W2;
      bwd[base + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) {
            ok = bwd[k * W2 + e] === 1;
          } else {
            ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }

    const canEmpty = this.canEmpty;
    canEmpty.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }

    const fillMark = this.fillMark;
    fillMark.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const fbase = j * W1;
      const bbase = j * W2;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        let left;
        if (j === 0) {
          left = fwd[s] === 1;
        } else {
          left = s >= 1 && line[s - 1] !== FILLED && fwd[fbase + s - 1] === 1;
        }
        if (!left) continue;
        const e = s + len;
        let right;
        if (j === k - 1) {
          right = bwd[k * W2 + e] === 1;
        } else {
          right = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }

    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      if (line[c] === FILLED) out[c] = FILLED;
      else if (line[c] === EMPTY) out[c] = EMPTY;
      else out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Number of line arrangements, capped; used only to choose a branch.
  count(line, clue) {
    const L = line.length;
    const k = clue.length;
    if (k === 0) {
      for (let c = 0; c < L; c++) if (line[c] === FILLED) return 0;
      return 1;
    }
    let sum = 0;
    for (let j = 0; j < k; j++) sum += clue[j];
    if (sum + (k - 1) > L) return 0;
    if (sum + (k - 1) === L) {
      let pos = 0;
      for (let j = 0; j < k; j++) {
        if (j > 0) {
          if (line[pos] === FILLED) return 0;
          pos++;
        }
        const len = clue[j];
        for (let t = 0; t < len; t++, pos++) if (line[pos] === EMPTY) return 0;
      }
      while (pos < L) if (line[pos++] === FILLED) return 0;
      return 1;
    }

    this.prefix(line, L);
    const emptyBefore = this.emptyBefore;
    const filledBefore = this.filledBefore;
    const noEmpty = (a, b) => emptyBefore[b] === emptyBefore[a];
    const noFilled = (a, b) => filledBefore[b] === filledBefore[a];

    const W1 = L + 1;
    const cnt = this.cnt;
    for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = base - W1;
      cnt[base] = 0;
      for (let i = 1; i <= L; i++) {
        let c = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) c += cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) c += cnt[prev + s - 1];
        }
        cnt[base + i] = c > COUNT_CAP ? COUNT_CAP : c;
      }
    }
    return cnt[k * W1 + L];
  }
}

function propagate(puzzle, grid, engine, work, budget, dirtyRows, dirtyCols) {
  const W = puzzle.W;
  const H = puzzle.H;
  const rows = puzzle.rows;
  const cols = puzzle.cols;
  const rowDirty = dirtyRows || new Uint8Array(H).fill(1);
  const colDirty = dirtyCols || new Uint8Array(W).fill(1);
  const rowBuf = new Uint8Array(W);
  const rowOut = new Uint8Array(W);
  const colBuf = new Uint8Array(H);
  const colOut = new Uint8Array(H);

  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        const v = grid[y * W + x];
        rowBuf[x] = v;
        if (v === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!sameClue(lineClue(rowBuf), rows[y])) return CONTRADICTION;
        continue;
      }
      work.n++;
      if (work.n > budget) return BUDGET;
      if (!engine.solve(rowBuf, rows[y], rowOut)) return CONTRADICTION;
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + x];
        colBuf[y] = v;
        if (v === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!sameClue(lineClue(colBuf.subarray(0, H)), cols[x])) return CONTRADICTION;
        continue;
      }
      work.n++;
      if (work.n > budget) return BUDGET;
      if (!engine.solve(colBuf, cols[x], colOut)) return CONTRADICTION;
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return STUCK;
  return verify(puzzle, grid) ? SOLVED : CONTRADICTION;
}

function branchOrder(puzzle, grid, cell, engine) {
  const W = puzzle.W;
  const H = puzzle.H;
  const y = (cell / W) | 0;
  const x = cell % W;
  const rowUnknown = (() => {
    let n = 0;
    for (let i = 0; i < W; i++) if (grid[y * W + i] === UNKNOWN) n++;
    return n;
  })();
  const colUnknown = (() => {
    let n = 0;
    for (let i = 0; i < H; i++) if (grid[i * W + x] === UNKNOWN) n++;
    return n;
  })();
  const useRow = rowUnknown <= colUnknown;
  const L = useRow ? W : H;
  const line = engine.tmpLine;
  for (let i = 0; i < L; i++) line[i] = useRow ? grid[y * W + i] : grid[i * W + x];
  const clue = useRow ? puzzle.rows[y] : puzzle.cols[x];
  const total = engine.count(line.subarray(0, L), clue);
  if (total <= 1) return [FILLED, EMPTY];
  const pos = useRow ? x : y;
  const old = line[pos];
  line[pos] = FILLED;
  const filled = engine.count(line.subarray(0, L), clue);
  line[pos] = old;
  return filled * 2 >= total ? [FILLED, EMPTY] : [EMPTY, FILLED];
}

function gridText(puzzle, grid) {
  const W = puzzle.W;
  const H = puzzle.H;
  const lines = new Array(H);
  for (let y = 0; y < H; y++) {
    let s = '';
    const base = y * W;
    for (let x = 0; x < W; x++) s += grid[base + x] === FILLED ? '#' : '.';
    lines[y] = s;
  }
  return lines.join('\n') + '\n';
}


function findBestLine(puzzle, grid, engine) {
  const W = puzzle.W;
  const H = puzzle.H;
  let best = null;
  let bestCount = Infinity;
  const rowBuf = new Uint8Array(W);
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    const base = y * W;
    for (let x = 0; x < W; x++) {
      const v = grid[base + x];
      rowBuf[x] = v;
      if (v === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const c = engine.count(rowBuf, puzzle.rows[y]);
    if (c === 0) return { type: 'row', idx: y, count: 0, line: rowBuf.slice(0, W) };
    if (c > 1 && c < bestCount) {
      bestCount = c;
      best = { type: 'row', idx: y, count: c, line: rowBuf.slice(0, W) };
    }
  }
  const colBuf = new Uint8Array(H);
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) {
      const v = grid[y * W + x];
      colBuf[y] = v;
      if (v === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const c = engine.count(colBuf, puzzle.cols[x]);
    if (c === 0) return { type: 'col', idx: x, count: 0, line: colBuf.slice(0, H) };
    if (c > 1 && c < bestCount) {
      bestCount = c;
      best = { type: 'col', idx: x, count: c, line: colBuf.slice(0, H) };
    }
  }
  return best;
}

function enumeratePatterns(line, clue, limit) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Uint8Array(L);
  let overflow = false;

  function rec(pos, j) {
    if (overflow) return;
    if (j === k) {
      for (let i = pos; i < L; i++) {
        if (line[i] === FILLED) return;
        cur[i] = EMPTY;
      }
      out.push(cur.slice(0, L));
      if (out.length >= limit) overflow = true;
      return;
    }
    if (pos >= L) return;

    if (line[pos] !== FILLED) {
      cur[pos] = EMPTY;
      rec(pos + 1, j);
      if (overflow) return;
    }

    const len = clue[j];
    if (pos + len <= L) {
      let ok = true;
      for (let t = 0; t < len; t++) {
        if (line[pos + t] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (ok) {
        for (let t = 0; t < len; t++) cur[pos + t] = FILLED;
        if (j === k - 1) {
          rec(pos + len, k);
        } else if (pos + len < L && line[pos + len] !== FILLED) {
          cur[pos + len] = EMPTY;
          rec(pos + len + 1, j + 1);
        }
      }
    }
  }

  rec(0, 0);
  return overflow ? null : out;
}

function applyPattern(grid, puzzle, line, pattern) {
  const W = puzzle.W;
  if (line.type === 'row') {
    const base = line.idx * W;
    for (let x = 0; x < W; x++) grid[base + x] = pattern[x];
  } else {
    for (let y = 0; y < puzzle.H; y++) grid[y * W + line.idx] = pattern[y];
  }
}

function chooseCellInLine(puzzle, grid, line) {
  const W = puzzle.W;
  const H = puzzle.H;
  if (line.type === 'row') {
    let best = -1;
    let bestScore = Infinity;
    const base = line.idx * W;
    for (let x = 0; x < W; x++) {
      if (grid[base + x] !== UNKNOWN) continue;
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      const score = n * 10000 + Math.abs(x - (W - 1) / 2);
      if (score < bestScore) {
        bestScore = score;
        best = base + x;
      }
    }
    return best;
  }
  let best = -1;
  let bestScore = Infinity;
  for (let y = 0; y < H; y++) {
    if (grid[y * W + line.idx] !== UNKNOWN) continue;
    let n = 0;
    const base = y * W;
    for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) n++;
    const score = n * 10000 + Math.abs(y - (H - 1) / 2);
    if (score < bestScore) {
      bestScore = score;
      best = y * W + line.idx;
    }
  }
  return best;
}


function solvePuzzle(puzzle, budget) {
  const maxK = Math.max(
    1,
    ...puzzle.rows.map((r) => r.length),
    ...puzzle.cols.map((c) => c.length),
  );
  const engine = new LineEngine(Math.max(puzzle.W, puzzle.H), maxK);
  const N = puzzle.W * puzzle.H;
  const work = { n: 0 };
  let best = new Uint8Array(N);
  let bestUnknown = N;
  let stopped = false;

  function note(grid) {
    const u = countUnknown(grid);
    if (u < bestUnknown) {
      bestUnknown = u;
      best = grid.slice();
    }
  }

  function tryValue(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const y = (cell / puzzle.W) | 0;
    const x = cell % puzzle.W;
    const dr = new Uint8Array(puzzle.H);
    const dc = new Uint8Array(puzzle.W);
    dr[y] = 1;
    dc[x] = 1;
    const st = propagate(puzzle, g, engine, work, budget, dr, dc);
    if (st === BUDGET) stopped = true;
    return { grid: g, status: st };
  }


  function fullProbe(startGrid) {
    const grid = startGrid.slice();
    for (let pass = 0; pass < 80; pass++) {
      let changed = false;
      for (let i = 0; i < N; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const a = tryValue(grid, i, FILLED);
        if (stopped) return { status: 'budget' };
        if (a.status === SOLVED) return { status: 'solved', grid: a.grid };
        const b = tryValue(grid, i, EMPTY);
        if (stopped) return { status: 'budget' };
        if (b.status === SOLVED) return { status: 'solved', grid: b.grid };
        if (a.status === CONTRADICTION && b.status === CONTRADICTION) return { status: 'contradiction' };
        if (a.status === CONTRADICTION) {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === CONTRADICTION) {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let j = 0; j < N; j++) {
            if (grid[j] === UNKNOWN && a.grid[j] !== UNKNOWN && a.grid[j] === b.grid[j]) {
              grid[j] = a.grid[j];
              changed = true;
            }
          }
        }
      }
      if (!changed) return { status: 'stuck', grid };
      const st = propagate(puzzle, grid, engine, work, budget, null, null);
      if (st === SOLVED) return { status: 'solved', grid };
      if (st === CONTRADICTION) return { status: 'contradiction' };
      if (st === BUDGET) {
        stopped = true;
        return { status: 'budget' };
      }
    }
    return { status: 'stuck', grid };
  }

  function visit(grid, dr, dc, settled, depth) {
    if (stopped) return null;
    if (depth > 4000) return null;

    if (!settled) {
      const st = propagate(puzzle, grid, engine, work, budget, dr, dc);
      if (st === SOLVED) return grid;
      if (st === BUDGET) {
        stopped = true;
        return null;
      }
      if (st === CONTRADICTION) return null;
    }
    note(grid);

    if (depth === 0 && N <= 2500) {
      const fp = fullProbe(grid);
      if (fp.status === 'budget') return null;
      if (fp.status === 'contradiction') return null;
      if (fp.status === 'solved') return fp.grid;
      grid = fp.grid;
      note(grid);
    }

    const line = findBestLine(puzzle, grid, engine);
    if (!line) return null;
    if (line.count === 0) return null;

    const PATTERN_LIMIT = 12;
    if (line.count > 1 && line.count <= PATTERN_LIMIT) {
      const patterns = enumeratePatterns(line.line, line.type === 'row' ? puzzle.rows[line.idx] : puzzle.cols[line.idx], PATTERN_LIMIT);
      if (patterns && patterns.length > 0) {
        for (let i = 0; i < patterns.length; i++) {
          const g = grid.slice();
          applyPattern(g, puzzle, line, patterns[i]);
          const ddr = line.type === 'row' ? new Uint8Array(puzzle.H) : new Uint8Array(puzzle.H).fill(1);
          const ddc = line.type === 'col' ? new Uint8Array(puzzle.W) : new Uint8Array(puzzle.W).fill(1);
          if (line.type === 'row') ddr[line.idx] = 1;
          else ddc[line.idx] = 1;
          const r = visit(g, ddr, ddc, false, depth + 1);
          if (r) return r;
          if (stopped) return null;
        }
        return null;
      }
    }

    const cell = chooseCellInLine(puzzle, grid, line);
    if (cell < 0) return null;

    // Look ahead on one cell: it often proves a value or fixes common cells.
    const a = tryValue(grid, cell, FILLED);
    if (stopped) return null;
    const b = tryValue(grid, cell, EMPTY);
    if (stopped) return null;

    if (a.status === SOLVED) return a.grid;
    if (b.status === SOLVED) return b.grid;
    if (a.status === CONTRADICTION && b.status === CONTRADICTION) return null;
    if (a.status === CONTRADICTION) return visit(b.grid, null, null, true, depth + 1);
    if (b.status === CONTRADICTION) return visit(a.grid, null, null, true, depth + 1);

    // Both are still possible: any cell both settle the same way is forced.
    let changed = false;
    for (let i = 0; i < N; i++) {
      if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
        grid[i] = a.grid[i];
        changed = true;
      }
    }
    if (changed) return visit(grid, null, null, false, depth + 1);

    // Try the more constrained branch first.
    const first = countUnknown(a.grid) <= countUnknown(b.grid) ? a : b;
    const second = first === a ? b : a;
    let r = visit(first.grid, null, null, true, depth + 1);
    if (r) return r;
    if (stopped) return null;
    return visit(second.grid, null, null, true, depth + 1);
  }

  const result = visit(new Uint8Array(N), null, null, false, 0);
  return { grid: result || best, work: work.n, solved: Boolean(result) };
}


function parseSatGrid(text, puzzle) {
  const lines = text.replace(/\r/g, '').trimEnd().split('\n');
  if (lines.length !== puzzle.H) return null;
  const grid = new Uint8Array(puzzle.W * puzzle.H);
  for (let y = 0; y < puzzle.H; y++) {
    const line = lines[y];
    if (line.length !== puzzle.W || !/^[#.]+$/.test(line)) return null;
    for (let x = 0; x < puzzle.W; x++) grid[y * puzzle.W + x] = line[x] === '#' ? FILLED : EMPTY;
  }
  return verify(puzzle, grid) ? grid : null;
}

function runSat(id, inputPath, puzzle, cap) {
  const tmp = join('/tmp', `nonogram-sat-${id}-${process.pid}.txt`);
  const args = [join(BOT_DIR, 'sat-run.js'), inputPath, tmp, String(cap), String(48 << 20)];
  const r = spawnSync(process.execPath, args, { encoding: 'utf8', maxBuffer: 4 << 20 });
  let stats = null;
  if (r.stderr) {
    const lines = r.stderr.split('\n');
    for (let i = lines.length - 1; i >= 0; i--) {
      if (lines[i].startsWith('{')) {
        try { stats = JSON.parse(lines[i]); } catch {}
        break;
      }
    }
  }
  const conflicts = stats && stats.stats && Number.isFinite(stats.stats.conflicts) ? stats.stats.conflicts : cap;
  if (r.status === 0 && stats && stats.ok) {
    const text = readFileSync(tmp, 'utf8');
    if (parseSatGrid(text, puzzle)) return { ok: true, text, conflicts };
  }
  return { ok: false, conflicts };
}

function main() {
  const I = '/input';
  const O = '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({ id, puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
  const large = puzzles.filter((p) => p.puzzle.W * p.puzzle.H > 3000);
  const satTargets = new Set(large.slice(0, 3).map((p) => p.id));
  let globalRemaining = 150000;
  const globalStart = globalRemaining;

  for (const { id, puzzle } of puzzles) {
    mkdirSync(join(O, id), { recursive: true });
    let method = 'fast';
    let solved = false;
    let work = 0;
    let satConflicts = 0;
    let wrote = false;
    if (satTargets.has(id)) {
      const cap = Math.min(80000, globalRemaining);
      if (cap > 0) {
        const r = runSat(id, join(I, id, 'puzzle.txt'), puzzle, cap);
        satConflicts = r.conflicts;
        globalRemaining -= r.conflicts;
        if (r.ok) {
          writeFileSync(join(O, id, 'solution.txt'), r.text);
          method = 'sat';
          solved = true;
          wrote = true;
        }
      }
    }
    if (!wrote) {
      const result = solvePuzzle(puzzle, 160000);
      work = result.work;
      solved = result.solved;
      writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, result.grid));
    }
    process.stderr.write(
      `${id} ${puzzle.W}x${puzzle.H} ${method} ${solved ? 'solved' : 'partial'} work=${work} satConflicts=${satConflicts}\n`,
    );
  }
  process.stderr.write(`sat global conflicts used=${globalStart - globalRemaining} remaining=${globalRemaining}\n`);
}

main();
