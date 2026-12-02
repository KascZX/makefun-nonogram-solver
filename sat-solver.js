'use strict';
/**
 * 省内存、确定性的数织（nonogram）SAT 求解器。
 *
 * 流程：
 *   1. 解析题目；
 *   2. 行/列 DP 线性求解推到不动点（确定性预处理，给出大量单元子句）；
 *   3. 用"顺序编码"（order encoding）把每行/列编码为只含 2~3 文字的子句，
 *      直接写入 Int32Array 子句池（不创建 JS 子句对象）；
 *   4. 自写 typed-array CDCL：双观察文字、VSIDS 堆、1UIP 学习+递归最小化、
 *      相位保存、Luby 重启、基于 LBD 的学习子句删除与子句池整理；
 *   5. 固定冲突预算（无计时截断、无随机数），结果自校验后输出。
 *
 * 导出：solveSat(puzzle, opts?) -> { ok: boolean, grid?: string[], status, stats }
 *   puzzle 可以是题目文本字符串，或 { width, height, rows, cols } 对象。
 * 命令行：node sat-solver.js <puzzle.txt> <out.txt>
 */

// ---------------------------------------------------------------- 解析

function parsePuzzle(text) {
  const lines = String(text).replace(/\r/g, '').split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s) => {
    const t = (s || '').trim();
    if (t === '') return [];
    const a = t.split(/\s+/).map(Number).filter((x) => x > 0);
    return a;
  };
  const rows = [];
  const cols = [];
  for (let i = 0; i < H; i++) rows.push(parseClue(lines[1 + i]));
  for (let i = 0; i < W; i++) cols.push(parseClue(lines[1 + H + i]));
  return { width: W, height: H, rows, cols };
}

// ---------------------------------------------------------------- 线性求解（DP）

/**
 * 单行求解。known: Int8Array(n)，0 未知 / 1 填充 / 2 空白。
 * 返回 null 表示矛盾；否则返回新的 Int8Array（可能更确定）。
 */
function solveLine(clue, known) {
  const n = known.length;
  const k = clue.length;
  const N = n + 1; // 末尾追加一个必空格子作为分隔
  const canFill = (i) => i < n && known[i] !== 2;
  const canEmpty = (i) => i >= n || known[i] !== 1;
  // badFill 前缀和：区间内不能填充的格子数
  const bad = new Int32Array(N + 1);
  for (let i = 0; i < N; i++) bad[i + 1] = bad[i] + (canFill(i) ? 0 : 1);
  const fillable = (a, len) => a + len <= n && bad[a + len] - bad[a] === 0;
  const K = k + 1;
  // f[i*K+j]: 前 i 格恰好放下前 j 块（每块含尾部空格）
  const f = new Uint8Array((N + 1) * K);
  f[0] = 1;
  for (let i = 0; i < N; i++) {
    for (let j = 0; j <= k; j++) {
      if (!f[i * K + j]) continue;
      if (canEmpty(i)) f[(i + 1) * K + j] = 1;
      if (j < k) {
        const b = clue[j];
        if (fillable(i, b) && canEmpty(i + b) && i + b + 1 <= N) f[(i + b + 1) * K + j + 1] = 1;
      }
    }
  }
  if (!f[N * K + k]) return null;
  // g[i*K+j]: 从第 i 格到结尾恰好放下块 j..k-1
  const g = new Uint8Array((N + 1) * K);
  g[N * K + k] = 1;
  for (let i = N - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let ok = 0;
      if (canEmpty(i) && g[(i + 1) * K + j]) ok = 1;
      if (!ok && j < k) {
        const b = clue[j];
        if (i + b + 1 <= N && fillable(i, b) && canEmpty(i + b) && g[(i + b + 1) * K + j + 1]) ok = 1;
      }
      g[i * K + j] = ok;
    }
  }
  const empOK = new Uint8Array(n);
  const fillDiff = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    if (!canEmpty(i)) continue;
    for (let j = 0; j <= k; j++) {
      if (f[i * K + j] && g[(i + 1) * K + j]) { empOK[i] = 1; break; }
    }
  }
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (f[s * K + j] && fillable(s, b) && canEmpty(s + b) && g[(s + b + 1) * K + j + 1]) {
        fillDiff[s]++;
        fillDiff[s + b]--;
        if (s + b < n) empOK[s + b] = 1; // 块尾分隔格可以为空
      }
    }
  }
  const out = new Int8Array(n);
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += fillDiff[i];
    const cf = run > 0;
    const ce = empOK[i] === 1;
    if (!cf && !ce) return null;
    out[i] = cf && ce ? 0 : cf ? 1 : 2;
  }
  return out;
}

/** 行列交替线性求解到不动点。返回 Int8Array(W*H) 或 null（矛盾）。 */
function lineSolveAll(pz) {
  const { width: W, height: H, rows, cols } = pz;
  const grid = new Int8Array(W * H);
  const dirtyR = new Uint8Array(H).fill(1);
  const dirtyC = new Uint8Array(W).fill(1);
  let changed = true;
  while (changed) {
    changed = false;
    for (let r = 0; r < H; r++) {
      if (!dirtyR[r]) continue;
      dirtyR[r] = 0;
      const line = grid.subarray(r * W, r * W + W);
      const res = solveLine(rows[r], line);
      if (!res) return null;
      for (let c = 0; c < W; c++) {
        if (res[c] !== line[c]) { line[c] = res[c]; dirtyC[c] = 1; changed = true; }
      }
    }
    for (let c = 0; c < W; c++) {
      if (!dirtyC[c]) continue;
      dirtyC[c] = 0;
      const line = new Int8Array(H);
      for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
      const res = solveLine(cols[c], line);
      if (!res) return null;
      for (let r = 0; r < H; r++) {
        if (res[r] !== line[r]) { grid[r * W + c] = res[r]; dirtyR[r] = 1; changed = true; }
      }
    }
  }
  return grid;
}

// ---------------------------------------------------------------- CDCL 求解器

const HDR = 2; // 子句头：[size, lbd|learntFlag]
const LEARNT = 1 << 30;

class Solver {
  constructor() {
    this.nVars = 0;
    this.cap = 1 << 16;
    this.arena = new Int32Array(this.cap);
    this.top = 0;
    this.origs = [];
    this.learnts = [];
    this.ok = true;
    this.pendingUnits = [];
  }

  newVar() { return this.nVars++; }

  alloc(lits, learnt, lbd) {
    const need = this.top + HDR + lits.length;
    if (need > this.cap) {
      let nc = this.cap;
      while (nc < need) nc *= 2;
      const na = new Int32Array(nc);
      na.set(this.arena.subarray(0, this.top));
      this.arena = na;
      this.cap = nc;
    }
    const cr = this.top;
    const a = this.arena;
    a[cr] = lits.length;
    a[cr + 1] = (learnt ? LEARNT : 0) | lbd;
    for (let i = 0; i < lits.length; i++) a[cr + HDR + i] = lits[i];
    this.top = need;
    return cr;
  }

  /** 求解前添加原始子句（文字 = 2*var + 取反位）。 */
  addClause(lits) {
    if (!this.ok) return;
    // 去重 / 重言式检测（子句很短，直接 O(n^2)）
    const out = [];
    for (const l of lits) {
      let dup = false;
      for (const m of out) {
        if (m === l) { dup = true; break; }
        if (m === (l ^ 1)) return; // 重言式
      }
      if (!dup) out.push(l);
    }
    if (out.length === 0) { this.ok = false; return; }
    if (out.length === 1) { this.pendingUnits.push(out[0]); return; }
    this.origs.push(this.alloc(out, false, 0));
  }

  init() {
    const n = this.nVars;
    this.vals = new Int8Array(2 * n); // 1 真 / -1 假 / 0 未赋值
    this.level = new Int32Array(n);
    this.reason = new Int32Array(n).fill(-1);
    this.trail = new Int32Array(n);
    this.trailLen = 0;
    this.qhead = 0;
    this.trailLim = [];
    this.seen = new Uint8Array(n);
    this.polarity = new Uint8Array(n).fill(1); // 1 = 取反（默认先试 false）
    this.activity = new Float64Array(n);
    this.varInc = 1;
    this.heap = new Int32Array(n);
    this.heapIdx = new Int32Array(n).fill(-1);
    this.heapSize = 0;
    this.lvlStamp = new Int32Array(n + 1);
    this.stampCounter = 0;
    for (let v = 0; v < n; v++) this.heapInsert(v);
    this.buildWatches();
  }

  buildWatches() {
    const n2 = 2 * this.nVars;
    const ws = new Array(n2);
    for (let i = 0; i < n2; i++) ws[i] = [];
    const a = this.arena;
    const add = (cr) => {
      const l0 = a[cr + HDR], l1 = a[cr + HDR + 1];
      ws[l0].push(cr, l1);
      ws[l1].push(cr, l0);
    };
    for (const cr of this.origs) add(cr);
    for (const cr of this.learnts) add(cr);
    this.watches = ws;
  }

  // ---- VSIDS 堆（最大堆，活动度相同按变量编号小者优先，保证确定性）
  heapLess(a, b) {
    const x = this.activity[a], y = this.activity[b];
    return x > y || (x === y && a < b);
  }
  heapUp(i) {
    const h = this.heap, hi = this.heapIdx;
    const v = h[i];
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!this.heapLess(v, h[p])) break;
      h[i] = h[p]; hi[h[i]] = i; i = p;
    }
    h[i] = v; hi[v] = i;
  }
  heapDown(i) {
    const h = this.heap, hi = this.heapIdx, n = this.heapSize;
    const v = h[i];
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && this.heapLess(h[c + 1], h[c])) c++;
      if (!this.heapLess(h[c], v)) break;
      h[i] = h[c]; hi[h[i]] = i; i = c;
    }
    h[i] = v; hi[v] = i;
  }
  heapInsert(v) {
    if (this.heapIdx[v] >= 0) return;
    const i = this.heapSize++;
    this.heap[i] = v; this.heapIdx[v] = i;
    this.heapUp(i);
  }
  heapPop() {
    const h = this.heap;
    const v = h[0];
    this.heapIdx[v] = -1;
    this.heapSize--;
    if (this.heapSize > 0) {
      h[0] = h[this.heapSize];
      this.heapIdx[h[0]] = 0;
      this.heapDown(0);
    }
    return v;
  }
  bumpVar(v) {
    const act = this.activity;
    if ((act[v] += this.varInc) > 1e100) {
      for (let i = 0; i < this.nVars; i++) act[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapIdx[v] >= 0) this.heapUp(this.heapIdx[v]);
  }

  // ---- 赋值 / 传播
  enqueue(lit, cr) {
    const v = lit >> 1;
    this.vals[lit] = 1;
    this.vals[lit ^ 1] = -1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = cr;
    this.trail[this.trailLen++] = lit;
  }

  propagate() {
    const vals = this.vals, watches = this.watches;
    let confl = -1;
    while (this.qhead < this.trailLen) {
      const a = this.arena; // 传播中不分配，引用稳定
      const p = this.trail[this.qhead++];
      const falseLit = p ^ 1;
      const ws = watches[falseLit];
      const len = ws.length;
      let i = 0, j = 0;
      while (i < len) {
        const cr = ws[i], blk = ws[i + 1];
        i += 2;
        if (vals[blk] === 1) { ws[j++] = cr; ws[j++] = blk; continue; }
        const base = cr + HDR;
        if (a[base] === falseLit) { a[base] = a[base + 1]; a[base + 1] = falseLit; }
        const first = a[base];
        if (first !== blk && vals[first] === 1) { ws[j++] = cr; ws[j++] = first; continue; }
        const size = a[cr];
        let found = false;
        for (let kk = 2; kk < size; kk++) {
          const l = a[base + kk];
          if (vals[l] !== -1) {
            a[base + 1] = l; a[base + kk] = falseLit;
            watches[l].push(cr, first);
            found = true;
            break;
          }
        }
        if (found) continue;
        ws[j++] = cr; ws[j++] = first;
        if (vals[first] === -1) {
          confl = cr;
          while (i < len) { ws[j++] = ws[i++]; }
          this.qhead = this.trailLen;
        } else {
          this.enqueue(first, cr);
        }
      }
      ws.length = j;
      if (confl >= 0) break;
    }
    return confl;
  }

  cancelUntil(lvl) {
    if (this.trailLim.length <= lvl) return;
    const lim = this.trailLim[lvl];
    for (let i = this.trailLen - 1; i >= lim; i--) {
      const lit = this.trail[i];
      const v = lit >> 1;
      this.vals[lit] = 0; this.vals[lit ^ 1] = 0;
      this.reason[v] = -1;
      this.polarity[v] = lit & 1;
      this.heapInsert(v);
    }
    this.trailLen = lim;
    this.qhead = lim;
    this.trailLim.length = lvl;
  }

  // ---- 冲突分析
  analyze(confl) {
    const a = this.arena, seen = this.seen, level = this.level;
    const dl = this.trailLim.length;
    const out = [-1];
    let pathC = 0, p = -1, idx = this.trailLen - 1;
    do {
      const size = a[confl];
      const base = confl + HDR;
      for (let k = p === -1 ? 0 : 1; k < size; k++) {
        const q = a[base + k];
        const v = q >> 1;
        if (!seen[v] && level[v] > 0) {
          this.bumpVar(v);
          seen[v] = 1;
          if (level[v] >= dl) pathC++;
          else out.push(q);
        }
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx];
      idx--;
      confl = this.reason[p >> 1];
      seen[p >> 1] = 0;
      pathC--;
    } while (pathC > 0);
    out[0] = p ^ 1;

    // 递归最小化
    const toClear = out.slice(1);
    let absLevels = 0;
    for (let i = 1; i < out.length; i++) absLevels |= 1 << (level[out[i] >> 1] & 31);
    let j = 1;
    for (let i = 1; i < out.length; i++) {
      const v = out[i] >> 1;
      if (this.reason[v] < 0 || !this.litRedundant(out[i], absLevels, toClear)) out[j++] = out[i];
    }
    out.length = j;
    for (const l of toClear) seen[l >> 1] = 0;

    // 回跳层：把最高层文字放到下标 1
    let bt = 0;
    if (out.length > 1) {
      let mi = 1;
      for (let i = 2; i < out.length; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
      const t = out[1]; out[1] = out[mi]; out[mi] = t;
      bt = level[out[1] >> 1];
    }
    // LBD
    const stamp = ++this.stampCounter;
    let lbd = 0;
    for (const l of out) {
      const lv = level[l >> 1];
      if (this.lvlStamp[lv] !== stamp) { this.lvlStamp[lv] = stamp; lbd++; }
    }
    return { out, bt, lbd };
  }

  litRedundant(lit, absLevels, toClear) {
    const a = this.arena, seen = this.seen, level = this.level, reason = this.reason;
    const stack = [lit];
    const top = toClear.length;
    while (stack.length > 0) {
      const q = stack.pop();
      const cr = reason[q >> 1];
      const size = a[cr];
      for (let k = 1; k < size; k++) {
        const l = a[cr + HDR + k];
        const v = l >> 1;
        if (!seen[v] && level[v] > 0) {
          if (reason[v] >= 0 && (absLevels & (1 << (level[v] & 31))) !== 0) {
            seen[v] = 1;
            stack.push(l);
            toClear.push(l);
          } else {
            for (let t = top; t < toClear.length; t++) seen[toClear[t] >> 1] = 0;
            toClear.length = top;
            return false;
          }
        }
      }
    }
    return true;
  }

  // ---- 学习子句删除（只在第 0 层调用）+ 子句池整理
  reduceDB() {
    const a = this.arena;
    const ls = this.learnts;
    const keep = [];
    const cand = [];
    for (let i = 0; i < ls.length; i++) {
      const cr = ls[i];
      const lbd = a[cr + 1] & ~LEARNT;
      if (lbd <= 2) keep.push(cr); else cand.push(i);
    }
    // 按 LBD 升序，同 LBD 时新子句优先（稳定排序，确定性）
    cand.sort((x, y) => {
      const lx = a[ls[x] + 1] & ~LEARNT, ly = a[ls[y] + 1] & ~LEARNT;
      return lx - ly || y - x;
    });
    const half = cand.length >> 1;
    const kept = new Set();
    for (let i = 0; i < half; i++) kept.add(cand[i]);
    for (let i = 0; i < ls.length; i++) {
      const cr = ls[i];
      const lbd = a[cr + 1] & ~LEARNT;
      if (lbd > 2 && kept.has(i)) keep.push(cr);
    }
    keep.sort((x, y) => x - y);
    this.gc(keep);
  }

  /** 第 0 层整理：去掉已满足子句、删除假文字，重建观察表。 */
  gc(keepLearnts) {
    const old = this.arena;
    const vals = this.vals;
    this.arena = new Int32Array(this.cap);
    this.top = 0;
    const units = [];
    const relocate = (list, learnt) => {
      const res = [];
      for (const cr of list) {
        const size = old[cr];
        const lits = [];
        let sat = false;
        for (let k = 0; k < size; k++) {
          const l = old[cr + HDR + k];
          const v = vals[l];
          if (v === 1) { sat = true; break; }
          if (v === 0) lits.push(l);
        }
        if (sat) continue;
        if (lits.length === 0) { this.ok = false; continue; }
        if (lits.length === 1) { units.push(lits[0]); continue; }
        res.push(this.alloc(lits, learnt, old[cr + 1] & ~LEARNT));
      }
      return res;
    };
    this.origs = relocate(this.origs, false);
    this.learnts = relocate(keepLearnts, true);
    // 第 0 层的 reason 不再需要（分析时跳过第 0 层）
    for (let i = 0; i < this.trailLen; i++) this.reason[this.trail[i] >> 1] = -1;
    // 收缩池容量
    let nc = 1 << 16;
    while (nc < this.top * 2) nc *= 2;
    if (nc < this.cap) {
      this.arena = this.arena.slice(0, nc);
      this.cap = nc;
    }
    this.buildWatches();
    for (const u of units) {
      if (vals[u] === -1) this.ok = false;
      else if (vals[u] === 0) this.enqueue(u, -1);
    }
  }

  pickBranch() {
    while (this.heapSize > 0) {
      const v = this.heapPop();
      if (this.vals[2 * v] === 0) return 2 * v + this.polarity[v];
    }
    return -1;
  }

  /** 返回 'SAT' | 'UNSAT' | 'UNKNOWN' */
  solve(opts = {}) {
    const maxConflicts = opts.maxConflicts ?? 3000000;
    const maxArenaInts = opts.maxArenaInts ?? (48 << 20); // ~192MB 上限保护
    const restartBase = opts.restartBase ?? 100;
    this.stats = { conflicts: 0, decisions: 0, propagations: 0, restarts: 0, reduces: 0, learnts: 0 };
    if (!this.ok) return 'UNSAT';
    this.init();
    for (const u of this.pendingUnits) {
      if (this.vals[u] === -1) return 'UNSAT';
      if (this.vals[u] === 0) this.enqueue(u, -1);
    }
    if (this.propagate() >= 0) return 'UNSAT';
    let maxLearnts = Math.max(8000, this.origs.length / 3);
    let lubyIdx = 0;
    const st = this.stats;
    for (;;) {
      const limit = luby(2, lubyIdx++) * restartBase;
      let c = 0;
      for (;;) {
        const confl = this.propagate();
        if (confl >= 0) {
          st.conflicts++; c++;
          if (this.trailLim.length === 0) return 'UNSAT';
          const { out, bt, lbd } = this.analyze(confl);
          this.cancelUntil(bt);
          if (out.length === 1) {
            this.enqueue(out[0], -1);
          } else {
            const cr = this.alloc(out, true, lbd);
            this.learnts.push(cr);
            this.watches[out[0]].push(cr, out[1]);
            this.watches[out[1]].push(cr, out[0]);
            this.enqueue(out[0], cr);
          }
          this.varInc /= 0.95;
          if (st.conflicts >= maxConflicts) return 'UNKNOWN';
          if (this.top > maxArenaInts) return 'UNKNOWN';
          if (c >= limit) break;
        } else {
          const lit = this.pickBranch();
          if (lit < 0) return 'SAT';
          st.decisions++;
          this.trailLim.push(this.trailLen);
          this.enqueue(lit, -1);
        }
      }
      // 重启
      st.restarts++;
      this.cancelUntil(0);
      if (this.propagate() >= 0) return 'UNSAT';
      if (this.learnts.length >= maxLearnts) {
        st.reduces++;
        this.reduceDB();
        if (!this.ok) return 'UNSAT';
        if (this.propagate() >= 0) return 'UNSAT';
        maxLearnts *= 1.1;
      }
      st.learnts = this.learnts.length;
    }
  }

  modelValue(v) { return this.vals[2 * v] === 1; }
}

function luby(y, x) {
  let size = 1, seq = 0;
  while (size < x + 1) { seq++; size = 2 * size + 1; }
  while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
  return Math.pow(y, seq);
}

// ---------------------------------------------------------------- 编码

const TRUE = -1, FALSE = -2;

/**
 * 顺序编码：G(j,p) 表示"第 j 块起点 >= p"。
 * 所有子句长度 <= 3，无辅助变量。
 */
function encodeLine(S, clue, cellLit) {
  const n = cellLit.length;
  const k = clue.length;
  if (k === 0) {
    for (let c = 0; c < n; c++) S.addClause([cellLit[c] ^ 1]);
    return;
  }
  const lo = new Array(k), hi = new Array(k);
  let acc = 0;
  for (let j = 0; j < k; j++) { lo[j] = acc; acc += clue[j] + 1; }
  acc = 0;
  for (let j = k - 1; j >= 0; j--) { acc += clue[j]; hi[j] = n - acc; acc += 1; }
  for (let j = 0; j < k; j++) if (hi[j] < lo[j]) { S.ok = false; return; }
  const gBase = new Array(k);
  for (let j = 0; j < k; j++) {
    gBase[j] = S.nVars;
    for (let p = lo[j] + 1; p <= hi[j]; p++) S.newVar(); // G(j,p) -> var gBase + (p-lo-1)
  }
  const G = (j, p) => {
    if (p <= lo[j]) return TRUE;
    if (p > hi[j]) return FALSE;
    return 2 * (gBase[j] + p - lo[j] - 1);
  };
  const neg = (l) => (l === TRUE ? FALSE : l === FALSE ? TRUE : l ^ 1);
  const clause = (...ls) => {
    const out = [];
    for (const l of ls) {
      if (l === TRUE) return;
      if (l !== FALSE) out.push(l);
    }
    S.addClause(out);
  };
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    // 单调：G(j,p+1) -> G(j,p)
    for (let p = lo[j] + 1; p < hi[j]; p++) clause(neg(G(j, p + 1)), G(j, p));
    // 顺序：G(j,p) -> G(j+1,p+b+1)
    if (j + 1 < k) for (let p = lo[j] + 1; p <= hi[j]; p++) clause(neg(G(j, p)), G(j + 1, p + b + 1));
    // 覆盖：起点 ∈ [c-b+1, c] -> x_c
    for (let c = lo[j]; c <= hi[j] + b - 1; c++) clause(neg(G(j, c - b + 1)), G(j, c + 1), cellLit[c]);
  }
  // 未覆盖格必空
  for (let c = 0; c < n; c++) {
    const x = cellLit[c] ^ 1;
    clause(neg(G(0, c + 1)), x); // 在第 0 块之前
    for (let j = 0; j + 1 < k; j++) clause(G(j, c - clue[j] + 1), neg(G(j + 1, c + 1)), x);
    clause(G(k - 1, c - clue[k - 1] + 1), x); // 在最后一块之后
  }
}

// ---------------------------------------------------------------- 校验

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const ch of cells) {
    if (ch === '#') run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verifyGrid(pz, grid) {
  const { width: W, height: H, rows, cols } = pz;
  if (!grid || grid.length !== H) return false;
  const eq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  for (let r = 0; r < H; r++) {
    if (grid[r].length !== W || !/^[#.]*$/.test(grid[r])) return false;
    if (!eq(lineClue(grid[r]), rows[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    let s = '';
    for (let r = 0; r < H; r++) s += grid[r][c];
    if (!eq(lineClue(s), cols[c])) return false;
  }
  return true;
}

// ---------------------------------------------------------------- 主入口

function solveSat(puzzle, opts = {}) {
  const pz = typeof puzzle === 'string' ? parsePuzzle(puzzle) : puzzle;
  const { width: W, height: H, rows, cols } = pz;
  const stats = {};
  const known = lineSolveAll(pz);
  if (!known) return { ok: false, status: 'UNSAT', stats };
  let unknown = 0;
  for (let i = 0; i < known.length; i++) if (known[i] === 0) unknown++;
  stats.lineSolvedCells = W * H - unknown;
  stats.unknownCells = unknown;

  const S = new Solver();
  const cell = new Int32Array(W * H);
  for (let i = 0; i < W * H; i++) cell[i] = 2 * S.newVar();
  // 预处理得到的确定格作为单元子句
  for (let i = 0; i < W * H; i++) {
    if (known[i] === 1) S.addClause([cell[i]]);
    else if (known[i] === 2) S.addClause([cell[i] ^ 1]);
  }
  for (let r = 0; r < H; r++) encodeLine(S, rows[r], Array.from(cell.subarray(r * W, r * W + W)));
  for (let c = 0; c < W; c++) {
    const lits = [];
    for (let r = 0; r < H; r++) lits.push(cell[r * W + c]);
    encodeLine(S, cols[c], lits);
  }
  stats.vars = S.nVars;
  stats.clauses = S.origs.length;
  const status = S.solve(opts);
  Object.assign(stats, S.stats || {});
  stats.status = status;
  if (status !== 'SAT') return { ok: false, status, stats };
  const grid = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += S.modelValue(cell[r * W + c] >> 1) ? '#' : '.';
    grid.push(s);
  }
  if (!verifyGrid(pz, grid)) return { ok: false, status: 'VERIFY_FAILED', stats };
  return { ok: true, grid, status, stats };
}

module.exports = { solveSat, parsePuzzle, verifyGrid, lineSolveAll };

if (require.main === module) {
  const fs = require('fs');
  const [inPath, outPath] = process.argv.slice(2);
  if (!inPath || !outPath) {
    process.stderr.write('用法: node sat-solver.js <puzzle.txt> <out.txt>\n');
    process.exit(2);
  }
  const res = solveSat(fs.readFileSync(inPath, 'utf8'));
  process.stderr.write(JSON.stringify({ ok: res.ok, status: res.status, stats: res.stats }) + '\n');
  if (res.ok) {
    fs.writeFileSync(outPath, res.grid.join('\n') + '\n');
    process.exit(0);
  } else {
    fs.writeFileSync(outPath, 'FAILED ' + res.status + '\n');
    process.exit(1);
  }
}
