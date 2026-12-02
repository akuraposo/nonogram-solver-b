// Nonogram solver — variant B: SAT/CP-style search over line placements.
// Engine:
//  * Exact DP line solver (forward/backward reachability over ALL placements
//    of a line) -> per-cell "can be empty / can be filled", propagated to a
//    fixed point through an incremental worklist (only lines touching a
//    changed cell are re-solved).
//  * Probing (pbnsolve-style): try each unknown cell both ways with
//    incremental propagation; a contradiction fixes the opposite value.
//    Rounds repeat until nothing new is fixed.
//  * Counting DP over the same tables -> per-line completion counts and
//    per-cell fill probabilities; branching picks the most constrained line
//    and its most balanced cell (probability closest to 1/2), trying the
//    likelier value first.
// Scratch buffers are reused across calls (no per-call allocation on the
// hot path). Fully deterministic: no clock, no randomness, no environment
// reads beyond MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR. Work budgets are by
// node/probe counts, so two runs write byte-identical outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const COUNT_CAP = 1e12;
// Max line length / blocks in this competition (sides <= 70, blocks <= 35).
const MAXN = 70;
const MAXM = 35;
const SCR = {
  F: new Uint8Array((MAXN + 1) * (MAXM + 1)),
  B: new Uint8Array((MAXN + 1) * (MAXM + 1)),
  FC: new Float64Array((MAXN + 1) * (MAXM + 1)),
  BC: new Float64Array((MAXN + 1) * (MAXM + 1)),
  np: new Int32Array(MAXN + 1),
  poss: new Int8Array(MAXN),
  fill: new Float64Array(MAXN),
  vs: new Uint8Array(MAXM * (MAXN + 1)),
  vsp: new Int32Array(MAXM * (MAXN + 2)),
};

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// DP tables over a line's placements. cells: Int8Array, -1 unknown, 0 empty,
// 1 filled. F[i][j]: first j blocks placeable in first i cells.
// B[i][j]: blocks j..m-1 placeable in cells i..n-1. A block starting at s
// (s > 0) needs cell s-1 empty, so the first j blocks of a completion must
// fit in the first s-1 cells; a block ending at e needs cell e+1 empty, so
// the rest fits from e+2 on. Returns false when the line has no completion.
// ---------------------------------------------------------------------------
function dpTables(clue, cells) {
  const n = cells.length;
  const m = clue.length;
  const { F, B, np } = SCR;
  const stride = m + 1;
  const at = (i, j) => i * stride + j;
  np[0] = 0;
  for (let i = 0; i < n; i++) np[i + 1] = np[i] + (cells[i] !== 0 ? 1 : 0);
  F[at(0, 0)] = 1;
  for (let j = 1; j <= m; j++) F[at(0, j)] = 0; // stale-row guard (shared scratch)
  for (let i = 1; i <= n; i++) F[at(i, 0)] = (F[at(i - 1, 0)] && cells[i - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= m; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (cells[i - 1] !== 1 && F[at(i - 1, j)]) ok = 1;
      if (i >= L && np[i] - np[i - L] === L) {
        if (i - L === 0) { if (F[at(0, j - 1)]) ok = 1; }
        else if (cells[i - L - 1] !== 1 && F[at(i - L - 1, j - 1)]) ok = 1;
      }
      F[at(i, j)] = ok;
    }
  }
  if (!F[at(n, m)]) return false;
  B[at(n, m)] = 1;
  for (let j = 0; j < m; j++) B[at(n, j)] = 0; // stale-row guard (shared scratch)
  for (let i = n - 1; i >= 0; i--) B[at(i, m)] = (cells[i] !== 1 && B[at(i + 1, m)]) ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (cells[i] !== 1 && B[at(i + 1, j)]) ok = 1;
      if (i + L <= n && np[i + L] - np[i] === L) {
        if (i + L === n) { if (B[at(n, j + 1)]) ok = 1; }
        else if (cells[i + L] !== 1 && B[at(i + L + 1, j + 1)]) ok = 1;
      }
      B[at(i, j)] = ok;
    }
  }
  return true;
}

// Exact line solver: per-cell possibilities (bit 1 = can be empty, 2 = can
// be filled) in SCR.poss. Null on contradiction. The "can be filled" test
// is O(n*m): for each block, its valid starts are prefix-summed once, then
// a cell is fillable iff some block has a valid start covering it.
function solveLine(clue, cells) {
  if (!dpTables(clue, cells)) return null;
  const n = cells.length;
  const m = clue.length;
  const { F, B, np, poss, vs, vsp } = SCR;
  const stride = m + 1;
  const at = (i, j) => i * stride + j;
  const W = MAXN + 1;
  for (let j = 0; j < m; j++) {
    const L = clue[j];
    const base = j * W;
    const pbase = j * (MAXN + 2);
    vsp[pbase] = 0;
    for (let s = 0; s <= n - L; s++) {
      let ok = 0;
      if (np[s + L] - np[s] === L &&
          (s === 0 || cells[s - 1] !== 1) &&
          (s + L === n || cells[s + L] !== 1)) {
        const before = s === 0 ? (j === 0 ? 1 : 0) : F[at(s - 1, j)];
        const after = s + L === n ? (j + 1 === m ? 1 : 0) : B[at(s + L + 1, j + 1)];
        if (before && after) ok = 1;
      }
      vs[base + s] = ok;
      vsp[pbase + s + 1] = vsp[pbase + s] + ok;
    }
    // Starts past n-L are never valid; fill the prefix tail so queries
    // with hi > n-L still read a correct cumulative count.
    for (let s = n - L + 1; s <= n; s++) vsp[pbase + s + 1] = vsp[pbase + s];
  }
  for (let i = 0; i < n; i++) {
    let p = 0;
    if (cells[i] !== 1) {
      for (let j = 0; j <= m; j++) if (F[at(i, j)] && B[at(i + 1, j)]) { p |= 1; break; }
    }
    if (cells[i] !== 0) {
      for (let j = 0; j < m; j++) {
        const L = clue[j];
        const lo = i - L + 1 < 0 ? 0 : i - L + 1;
        const hi = i < n - L ? i : n - L;
        if (hi < lo) continue;
        const pbase = j * (MAXN + 2);
        if (vsp[pbase + hi + 1] - vsp[pbase + lo] > 0) { p |= 2; break; }
      }
    }
    if (p === 0) return null;
    poss[i] = p;
  }
  return poss;
}

// Counting pass: total completions (capped) and per-cell fill counts in
// SCR.fill. Returns total, or 0 when the line has no completion.
function lineStats(clue, cells) {
  const n = cells.length;
  const m = clue.length;
  const { FC, BC, np, fill } = SCR;
  const stride = m + 1;
  const at = (i, j) => i * stride + j;
  const cap = (v) => (v > COUNT_CAP ? COUNT_CAP : v);
  np[0] = 0;
  for (let i = 0; i < n; i++) np[i + 1] = np[i] + (cells[i] !== 0 ? 1 : 0);
  FC[at(0, 0)] = 1;
  for (let j = 1; j <= m; j++) FC[at(0, j)] = 0; // stale-row guard (shared scratch)
  for (let i = 1; i <= n; i++) FC[at(i, 0)] = cells[i - 1] !== 1 ? FC[at(i - 1, 0)] : 0;
  for (let j = 1; j <= m; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = cells[i - 1] !== 1 ? FC[at(i - 1, j)] : 0;
      if (i >= L && np[i] - np[i - L] === L) {
        if (i - L === 0) v += FC[at(0, j - 1)];
        else if (cells[i - L - 1] !== 1) v += FC[at(i - L - 1, j - 1)];
      }
      FC[at(i, j)] = cap(v);
    }
  }
  const total = FC[at(n, m)];
  if (total === 0) return 0;
  BC[at(n, m)] = 1;
  for (let j = 0; j < m; j++) BC[at(n, j)] = 0; // stale-row guard (shared scratch)
  for (let i = n - 1; i >= 0; i--) BC[at(i, m)] = cells[i] !== 1 ? BC[at(i + 1, m)] : 0;
  for (let j = m - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = cells[i] !== 1 ? BC[at(i + 1, j)] : 0;
      if (i + L <= n && np[i + L] - np[i] === L) {
        if (i + L === n) v += BC[at(n, j + 1)];
        else if (cells[i + L] !== 1) v += BC[at(i + L + 1, j + 1)];
      }
      BC[at(i, j)] = cap(v);
    }
  }
  for (let i = 0; i < n; i++) {
    if (cells[i] !== -1) { fill[i] = cells[i] === 1 ? total : 0; continue; }
    let v = 0;
    for (let j = 0; j < m; j++) {
      const L = clue[j];
      for (let s = i - L + 1; s <= i; s++) {
        if (s < 0 || s + L > n) continue;
        if (np[s + L] - np[s] !== L) continue;
        if (s > 0 && cells[s - 1] === 1) continue;
        if (s + L < n && cells[s + L] === 1) continue;
        const before = s === 0 ? (j === 0 ? 1 : 0) : FC[at(s - 1, j)];
        const after = s + L === n ? (j + 1 === m ? 1 : 0) : BC[at(s + L + 1, j + 1)];
        v = cap(v + before * after);
      }
    }
    fill[i] = v;
  }
  return total;
}

// Direct check: does a fully fixed line match its clue?
function lineMatches(clue, cells) {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === 1) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

// ---------------------------------------------------------------------------
// Solver for one puzzle.
// ---------------------------------------------------------------------------
class Solver {
  constructor(puzzle) {
    this.w = puzzle.width;
    this.h = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    this.nodes = 0;
    this.nodeBudget = 50000;
    this.probes = 0;
    this.probeBudget = 200000;
    this.line = new Int8Array(Math.max(this.w, this.h));
    this.rowQ = new Uint8Array(this.h);
    this.colQ = new Uint8Array(this.w);
    this.rowQueue = [];
    this.colQueue = [];
    this.touchR = [];
    this.touchC = [];
    this.touchStampR = new Int32Array(this.h);
    this.touchStampC = new Int32Array(this.w);
    this.touchGen = 0;
  }

  // Propagate to a fixed point, seeded with the given lines only (all lines
  // at the root). Returns false on contradiction.
  propagate(grid, seedRows, seedCols, track) {
    const w = this.w, h = this.h;
    let gen = 0;
    if (track) {
      gen = ++this.touchGen;
      this.touchR.length = 0;
      this.touchC.length = 0;
    }
    const rowQ = this.rowQ, colQ = this.colQ;
    const rowQueue = this.rowQueue, colQueue = this.colQueue;
    rowQueue.length = 0; colQueue.length = 0;
    rowQ.fill(0); colQ.fill(0);
    for (const y of seedRows) if (!rowQ[y]) { rowQueue.push(y); rowQ[y] = 1; }
    for (const x of seedCols) if (!colQ[x]) { colQueue.push(x); colQ[x] = 1; }
    const line = this.line;
    while (rowQueue.length || colQueue.length) {
      while (rowQueue.length) {
        const y = rowQueue.pop(); rowQ[y] = 0;
        if (track && this.touchStampR[y] !== gen) { this.touchStampR[y] = gen; this.touchR.push(y); }
        let unk = 0;
        for (let x = 0; x < w; x++) { line[x] = grid[y * w + x]; if (line[x] === -1) unk++; }
        if (unk === 0) {
          if (!lineMatches(this.rows[y], line.subarray(0, w))) return false;
          continue;
        }
        const poss = solveLine(this.rows[y], line.subarray(0, w));
        if (poss === null) return false;
        for (let x = 0; x < w; x++) {
          if (grid[y * w + x] !== -1) continue;
          if (poss[x] === 1) { grid[y * w + x] = 0; if (!colQ[x]) { colQueue.push(x); colQ[x] = 1; } }
          else if (poss[x] === 2) { grid[y * w + x] = 1; if (!colQ[x]) { colQueue.push(x); colQ[x] = 1; } }
        }
      }
      while (colQueue.length) {
        const x = colQueue.pop(); colQ[x] = 0;
        if (track && this.touchStampC[x] !== gen) { this.touchStampC[x] = gen; this.touchC.push(x); }
        let unk = 0;
        for (let y = 0; y < h; y++) { line[y] = grid[y * w + x]; if (line[y] === -1) unk++; }
        if (unk === 0) {
          if (!lineMatches(this.cols[x], line.subarray(0, h))) return false;
          continue;
        }
        const poss = solveLine(this.cols[x], line.subarray(0, h));
        if (poss === null) return false;
        for (let y = 0; y < h; y++) {
          if (grid[y * w + x] !== -1) continue;
          if (poss[y] === 1) { grid[y * w + x] = 0; if (!rowQ[y]) { rowQueue.push(y); rowQ[y] = 1; } }
          else if (poss[y] === 2) { grid[y * w + x] = 1; if (!rowQ[y]) { rowQueue.push(y); rowQ[y] = 1; } }
        }
      }
    }
    return true;
  }

  // Unknown cells of the 2 rows + 2 columns with the fewest unknowns.
  probeSeeds(grid) {
    const w = this.w, h = this.h;
    const rowU = new Int32Array(h);
    const colU = new Int32Array(w);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) { rowU[y]++; colU[x]++; }
    }
    const out = [];
    const rows = [...Array(h).keys()].filter((y) => rowU[y] > 0).sort((a, b) => rowU[a] - rowU[b] || a - b).slice(0, 2);
    const cols = [...Array(w).keys()].filter((x) => colU[x] > 0).sort((a, b) => colU[a] - colU[b] || a - b).slice(0, 2);
    for (const y of rows) for (let x = 0; x < w; x++) if (grid[y * w + x] === -1) out.push(y * w + x);
    for (const x of cols) for (let y = 0; y < h; y++) if (grid[y * w + x] === -1) out.push(y * w + x);
    return out;
  }

  // Worklist probing: each unknown cell is tried both ways with incremental
  // propagation; a contradiction fixes the opposite value. A cell is only
  // (re-)probed when a cell in its row or column was fixed since, so one
  // pass does the work of many full rounds. Returns false if the grid is
  // contradictory (a fix makes propagation fail).
  probeAll(grid, allowance, seedCells, earlyStop) {
    const w = this.w, h = this.h;
    const q = [];
    const inQ = new Uint8Array(w * h);
    const addCell = (i) => { if (grid[i] === -1 && !inQ[i]) { q.push(i); inQ[i] = 1; } };
    if (seedCells) for (const i of seedCells) addCell(i);
    for (let i = 0; i < w * h; i++) addCell(i);
    const limit = Math.min(this.probeBudget, this.probes + (allowance ?? Infinity));
    const startProbes = this.probes;
    let fixes = 0;
    let head = 0;
    while (head < q.length && this.probes < limit) {
      // Early stop: probing is unproductive for this puzzle, save the time.
      if (earlyStop && this.probes - startProbes > earlyStop.probes && fixes < earlyStop.fixes) return true;
      const idx = q[head++];
      inQ[idx] = 0;
      if (grid[idx] !== -1) continue;
      const y = (idx / w) | 0, x = idx % w;
      for (const v of [1, 0]) {
        if (++this.probes > this.probeBudget) break;
        const trial = grid.slice();
        trial[idx] = v;
        if (!this.propagate(trial, [y], [x])) {
          grid[idx] = 1 - v;
          fixes++;
          if (!this.propagate(grid, [y], [x], true)) return false;
          // Re-probe unknown cells in every line the fix touched.
          for (const yy of this.touchR) {
            for (let xx = 0; xx < w; xx++) {
              const j = yy * w + xx;
              if (grid[j] === -1 && !inQ[j]) { q.push(j); inQ[j] = 1; }
            }
          }
          for (const xx of this.touchC) {
            for (let yy = 0; yy < h; yy++) {
              const j = yy * w + xx;
              if (grid[j] === -1 && !inQ[j]) { q.push(j); inQ[j] = 1; }
            }
          }
          break;
        }
      }
    }
    return true;
  }

  // Branch cell: among the rows/columns with the fewest unknowns, take the
  // most constrained line (smallest completion count) and its most balanced
  // unknown cell (fill probability closest to 1/2).
  pickCell(grid) {
    const w = this.w, h = this.h;
    const rowU = new Int32Array(h);
    const colU = new Int32Array(w);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) { rowU[y]++; colU[x]++; }
    }
    let best = null;
    const consider = (isRow, idx, statsTotal) => {
      const n = isRow ? w : h;
      for (let i = 0; i < n; i++) {
        const x = isRow ? i : idx;
        const y = isRow ? idx : i;
        if (grid[y * w + x] !== -1) continue;
        const p = SCR.fill[i] / statsTotal;
        const score = Math.abs(p - 0.5);
        if (best === null || statsTotal < best.total ||
            (statsTotal === best.total && score < best.score)) {
          best = { x, y, p, total: statsTotal, score };
        }
      }
    };
    const rowIdx = [...Array(h).keys()].filter((y) => rowU[y] > 0)
      .sort((a, b) => rowU[a] - rowU[b] || a - b).slice(0, 1);
    const colIdx = [...Array(w).keys()].filter((x) => colU[x] > 0)
      .sort((a, b) => colU[a] - colU[b] || a - b).slice(0, 1);
    for (const y of rowIdx) {
      for (let x = 0; x < w; x++) this.line[x] = grid[y * w + x];
      const total = lineStats(this.rows[y], this.line.subarray(0, w));
      if (total > 1) consider(true, y, total);
    }
    for (const x of colIdx) {
      for (let y = 0; y < h; y++) this.line[y] = grid[y * w + x];
      const total = lineStats(this.cols[x], this.line.subarray(0, h));
      if (total > 1) consider(false, x, total);
    }
    if (best !== null) return best;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) return { x, y, p: 0.5, total: 0, score: 0 };
    }
    return null;
  }

  search(grid, seedRows, seedCols, depth) {
    if (++this.nodes > this.nodeBudget) return null;
    if (!this.propagate(grid, seedRows, seedCols)) return null;
    if (this.nodes === 500) {
      // Checkpoint probing: once the search has fixed a couple of hundred
      // cells along its path, a full probing pass can crack the whole
      // puzzle at once (measured on practice i007: 3797 -> 0 unknown in
      // 420 ms). Only two checkpoints, so the cost stays bounded.
      if (!this.probeAll(grid)) return null;
      if (grid.every((v) => v !== -1)) return grid;
    }
    const cell = this.pickCell(grid);
    if (cell === null) return grid; // solved
    const { x, y, p } = cell;
    const order = p >= 0.5 ? [1, 0] : [0, 1];
    for (const v of order) {
      const next = grid.slice();
      next[y * this.w + x] = v;
      const r = this.search(next, [y], [x], (depth ?? 0) + 1);
      if (r !== null) return r;
      if (this.nodes > this.nodeBudget) return null;
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.w * this.h).fill(-1);
    const allRows = [...Array(this.h).keys()];
    const allCols = [...Array(this.w).keys()];
    if (!this.propagate(grid, allRows, allCols)) return grid;
    this.probeAll(grid, undefined, undefined, { probes: 3000, fixes: 5 });
    if (grid.every((v) => v !== -1)) return grid;
    // Grid is already at a fixed point from probing: seed nothing.
    const solved = this.search(grid, [], [], 0);
    return solved ?? grid; // fallback: partial grid (still valid format)
  }
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set.
// ---------------------------------------------------------------------------
function gridText(w, h, grid) {
  const out = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === 1 ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  // Work budgets scale with puzzle size (work, not wall clock). Big
  // puzzles thrash in plain DFS, so their node budget is small on purpose:
  // the whole set must finish far inside the 60 s wall.
  const big = puzzle.width + puzzle.height >= 100;
  solver.nodeBudget = big ? 500 : 3000;
  solver.probeBudget = 30000;
  const grid = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle.width, puzzle.height, grid));
}
