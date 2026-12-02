// Nonogram solver — written from scratch for the make.fun bounty
// "Build the best nonogram solver, 2 December 2026".
//
// Approach (original implementation of standard techniques):
//  1. Exact line solving: for every row/column, a forward/backward dynamic
//     program over the block clues finds the cells that are the same in
//     EVERY placement consistent with the cells already known. Those cells
//     are forced. Rows and columns propagate to a fixed point.
//  2. Probing: when propagation stalls, try every unknown cell both
//     ways. A value that contradicts is ruled out (the other value, with
//     all its deductions, is kept), and cells both trials agree on are
//     set. On the practice set this alone resolves the 40-50 tier almost
//     completely. A probing pass that barely dents a still-huge unknown
//     set is abandoned early to save the work budget.
//  3. Depth-first search: branch on single cells (fewest-unknown line
//     first), with full probing at every node, until a full grid is found.
//  4. Determinism: all work is budgeted by counting line solves and search
//     nodes, never by the wall clock. No randomness, no clock reads, no
//     environment reads besides the input/output directory overrides the
//     starter also supports. Two runs therefore write identical bytes.
//  5. Fallback: if a puzzle exhausts its work budget, the best grid found
//     so far (unknown cells written as '.') is still written, so every
//     instance is always answered in the required format.
//
// Usage: node main.ts (reads $MAKEFUN_INPUT_DIR or /input, writes
// $MAKEFUN_OUTPUT_DIR or /output). One run answers the whole set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets (counts of line solves / search nodes: deterministic).
// Per-instance trial budget scales with puzzle size; the global cap keeps
// the whole 10-instance set comfortably inside the 60 s wall.
const TRIALS_PER_CELL = 40;
const TRIALS_BASE = 60000;
const NODES_PER_CELL = 0;
const NODES_BASE = 1200;
const GLOBAL_TRIAL_CAP = 800000;
const COUNT_CAP = 100000; // cap when counting placements in analyseLine
const DFS_MAX_UNKNOWN = 200; // search only when probing left this few cells

// ---------------------------------------------------------------- parsing

function parsePuzzle(text) {
  const lines = text.split('\n');
  const head = lines[0].trim().split(/\s+/);
  const width = Number(head[0]);
  const height = Number(head[1]);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ------------------------------------------------------------ line solving
// Scratch buffers reused across every line solve of one puzzle.
function makeScratch(p) {
  const maxL = Math.max(p.width, p.height);
  let maxK = 0;
  for (const c of p.rows) maxK = Math.max(maxK, c.length);
  for (const c of p.cols) maxK = Math.max(maxK, c.length);
  return {
    maxL,
    maxK,
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    cnt: new Int32Array((maxK + 1) * (maxL + 1)),
    fillMark: new Int32Array(maxL + 1),
    canEmpty: new Uint8Array(maxL),
    filledPref: new Int32Array(maxL + 1),
    emptyPref: new Int32Array(maxL + 1),
    line: new Int8Array(maxL),
    out: new Int8Array(maxL),
  };
}

// Analyse one line against its clue. Writes the forced value of every cell
// into `out` (UNKNOWN when a cell is not forced). Returns false on
// contradiction, true otherwise. Also returns the number of consistent
// placements (capped at COUNT_CAP) via the returned object.
function analyseLine(line, clue, out, S) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const { fwd, bwd, cnt, fillMark, canEmpty, filledPref, emptyPref } = S;
  filledPref[0] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < L; i++) {
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;

  // fwd[j][i]: first j blocks fit inside the first i cells.
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwd[base] = 0; // j blocks cannot fit in zero cells
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return { ok: false, placements: 0 };

  // bwd[j][i]: blocks j..k-1 fit inside cells [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    bwd[base + L] = 0; // no blocks left to place in an empty suffix
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // Count placements (capped), for choosing the most constrained line.
  for (let i = 0; i <= L; i++) cnt[i] = fwd[i] === 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (line[i - 1] !== FILLED) n += cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) n += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) n += cnt[prev + s - 1];
      }
      cnt[base + i] = n > COUNT_CAP ? COUNT_CAP : n;
    }
  }
  const placements = cnt[k * W + L];

  // Cells that may stay empty, and cells covered by some block placement.
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let i = 0; i <= L; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left =
        j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1
          ? bwd[k * W + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    if (line[c] !== UNKNOWN) {
      out[c] = line[c];
      continue;
    }
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return { ok: false, placements: 0 };
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return { ok: true, placements };
}

// Does a fully known line match its clue?
function lineMatches(line, clue) {
  let b = 0;
  let runLen = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === FILLED) runLen++;
    else if (runLen > 0) {
      if (b >= clue.length || clue[b] !== runLen) return false;
      b++;
      runLen = 0;
    }
  }
  if (runLen > 0) {
    if (b >= clue.length || clue[b] !== runLen) return false;
    b++;
  }
  return b === clue.length;
}

// ------------------------------------------------------------- propagation
// Propagate forced cells to a fixed point. dirtyRows/dirtyCols mark the
// lines to (re)check; lines that become dirty during the pass are checked
// again. Returns {status, work, over}: work = lines actually analysed;
// when the work exceeds `limit` it stops early with status 'stuck' and
// over=true (the grid keeps only sound deductions made so far).
function propagate(p, grid, S, dirtyRows, dirtyCols, limit) {
  const W = p.width;
  const H = p.height;
  const lim = limit === undefined ? Infinity : limit;
  let work = 0;
  const rowBuf = S.line;
  const rowOut = S.out;
  for (;;) {
    let changed = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!lineMatches(rowBuf.subarray(0, W), p.rows[y])) {
          return { status: 'contradiction', work, over: false };
        }
        continue;
      }
      if (++work > lim) return { status: 'stuck', work, over: true };
      const r = analyseLine(rowBuf.subarray(0, W), p.rows[y], rowOut, S);
      if (!r.ok) return { status: 'contradiction', work, over: false };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          dirtyCols[x] = 1;
          changed = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        rowBuf[y] = grid[y * W + x];
        if (rowBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!lineMatches(rowBuf.subarray(0, H), p.cols[x])) {
          return { status: 'contradiction', work, over: false };
        }
        continue;
      }
      if (++work > lim) return { status: 'stuck', work, over: true };
      const r = analyseLine(rowBuf.subarray(0, H), p.cols[x], rowOut, S);
      if (!r.ok) return { status: 'contradiction', work, over: false };
      for (let y = 0; y < H; y++) {
        if (rowOut[y] !== rowBuf[y]) {
          grid[y * W + x] = rowOut[y];
          dirtyRows[y] = 1;
          changed = true;
        }
      }
    }
    if (!changed) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work, over: false };
  return { status: 'solved', work, over: false };
}

function allDirty(p) {
  return {
    rows: new Uint8Array(p.height).fill(1),
    cols: new Uint8Array(p.width).fill(1),
  };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// One trial: copy the grid, set one cell, propagate from that cell's row
// and column only. The copy keeps only sound deductions. Returns the trial
// grid and its status; sets st.exhausted when the work budget runs out.
function trial(p, grid, S, cell, value, st, budget) {
  const g = grid.slice();
  g[cell] = value;
  const W = p.width;
  const d = { rows: new Uint8Array(p.height), cols: new Uint8Array(p.width) };
  d.rows[(cell / W) | 0] = 1;
  d.cols[cell % W] = 1;
  const r = propagate(p, g, S, d.rows, d.cols, budget.trials - st.trials);
  st.trials += r.work;
  if (r.over) st.exhausted = true;
  return { grid: g, status: r.status };
}

// Probing (the workhorse for the 40-50 tier): the grid is at a fixed
// point on entry. Try every unknown cell both ways; a value that
// contradicts is ruled out (the other value, with all its deductions, is
// kept), and cells both trials agree on are set. Repeat whole passes
// until a pass moves nothing. A pass that barely dents a still-huge
// unknown set is abandoned early: on such puzzles probing cannot crack
// the grid, and the work is better saved. Returns
// 'solved' | 'stuck' | 'contradiction'.
function probe(p, grid, S, st, budget) {
  const W = p.width;
  const H = p.height;
  let weakPasses = 0;
  for (;;) {
    const before = countUnknown(grid);
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(p, grid, S, cell, FILLED, st, budget);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, S, cell, EMPTY, st, budget);
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (st.exhausted) return 'stuck';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
        continue;
      }
      // Cells both trials agree on are forced.
      let changed = false;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          dr[(i / W) | 0] = 1;
          dc[i % W] = 1;
          changed = true;
        }
      }
      if (changed) {
        const r = propagate(p, grid, S, dr, dc, budget.trials - st.trials);
        st.trials += r.work;
        if (r.over) {
          st.exhausted = true;
          return 'stuck';
        }
        if (r.status !== 'stuck') return r.status;
        moved = true;
      }
    }
    if (!moved) return 'stuck';
    const after = countUnknown(grid);
    // Two consecutive passes that each shrink the unknown set by less
    // than 2% mean probing is not going to crack this puzzle (on the
    // practice set the solvable tier snowballs instead: its passes shrink
    // it by 6%, then 23%, 24%, 37%, ...). Stop and save the work budget.
    // A small remainder is always worth finishing: it is DFS-able.
    if (after > 150 && before - after < before / 50) {
      if (++weakPasses >= 2) return 'stuck';
    } else {
      weakPasses = 0;
    }
  }
}

// ------------------------------------------------------------------ search
// The unknown cell to branch on: the first unknown cell of the line with
// the fewest unknown cells (rows first, then columns, in order).
function branchCell(p, grid) {
  const W = p.width;
  const H = p.height;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// Depth-first search over single cells, with full probing at every node.
// The grid is at a fixed point on entry. Returns a solved grid or null.
function dfs(p, grid, S, st, budget) {
  const r = probe(p, grid, S, st, budget);
  if (r === 'solved') return grid;
  if (r === 'contradiction') return null;
  if (st.exhausted) return null;
  if (st.nodes >= budget.nodes) {
    st.exhausted = true;
    return null;
  }
  st.nodes++;
  const cell = branchCell(p, grid);
  if (cell < 0) return null;
  const W = p.width;
  for (const v of [FILLED, EMPTY]) {
    const g2 = grid.slice();
    g2[cell] = v;
    const d = { rows: new Uint8Array(p.height), cols: new Uint8Array(p.width) };
    d.rows[(cell / W) | 0] = 1;
    d.cols[cell % W] = 1;
    const r2 = propagate(p, g2, S, d.rows, d.cols, budget.trials - st.trials);
    st.trials += r2.work;
    if (r2.over) {
      st.exhausted = true;
      return null;
    }
    if (r2.status === 'solved') return g2;
    if (r2.status === 'contradiction') continue;
    const sol = dfs(p, g2, S, st, budget);
    if (sol) return sol;
    if (st.exhausted) return null;
  }
  return null;
}

function solvePuzzle(p, globalSt) {
  const cells = p.width * p.height;
  const S = makeScratch(p);
  const st = { trials: 0, nodes: 0, exhausted: false };
  const budget = {
    trials: Math.min(TRIALS_BASE + TRIALS_PER_CELL * cells, GLOBAL_TRIAL_CAP - globalSt.trials),
    nodes: NODES_BASE + NODES_PER_CELL * cells,
  };
  if (budget.trials < 5000) budget.trials = 5000;
  const grid = new Int8Array(cells);
  // 1. Line solving to a fixed point.
  const d0 = allDirty(p);
  const r0 = propagate(p, grid, S, d0.rows, d0.cols, budget.trials - st.trials);
  st.trials += r0.work;
  if (r0.over) st.exhausted = true;
  let solved = r0.status === 'solved';
  // 2. Probing: the main engine on the 40-50 tier.
  if (!solved && r0.status !== 'contradiction' && !st.exhausted) {
    const pr = probe(p, grid, S, st, budget);
    if (pr === 'solved') solved = true;
  }
  // 3. Depth-first search on what probing left, when little is left.
  let sol = null;
  if (!solved && !st.exhausted) {
    const unk = countUnknown(grid);
    if (unk > 0 && unk <= DFS_MAX_UNKNOWN) {
      sol = dfs(p, grid, S, st, budget);
      if (sol) solved = true;
    }
  }
  globalSt.trials += st.trials;
  globalSt.nodes += st.nodes;
  return {
    grid: sol ?? grid,
    solved,
    trials: st.trials,
    nodes: st.nodes,
    exhausted: st.exhausted,
    unknown: countUnknown(sol ?? grid),
  };
}

// -------------------------------------------------------------------- main
const globalSt = { trials: 0, nodes: 0 };
const DEBUG = process.env.MAKEFUN_DEBUG === '1';
for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const res = solvePuzzle(puzzle, globalSt);
  if (DEBUG) {
    console.error(`${id} ${puzzle.width}x${puzzle.height} solved=${res.solved} exhausted=${res.exhausted} trials=${res.trials} nodes=${res.nodes} unknown=${res.unknown}`);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(puzzle, res.grid));
}
