// Nonogram solver: exact DP line solving + propagation, incremental probing,
// and impact-guided branching. Deterministic: work is budgeted in DP work
// units, never by the clock.
import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const U = 0, F = 1, E = 2;
const TOTAL_WORK = 700000000;
const PHASE1_FRACTION = 0.5;

class Budget extends Error {}

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const parseClue = (s) => {
    const v = s.split(/\s+/).map(Number);
    return v.length === 1 && v[0] === 0 ? [] : v;
  };
  const rows = [];
  for (let r = 0; r < H; r++) rows.push(parseClue(lines[1 + r]));
  const cols = [];
  for (let c = 0; c < W; c++) cols.push(parseClue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

// Exact line solver: returns cells forced filled/empty across every placement
// of the clue blocks consistent with the current line states.
function lineForced(line, clue, ctx, keyId) {
  const n = line.length;
  const k = clue.length;
  let cacheKey = null;
  if (keyId !== undefined && ctx.cache) {
    let chars = '';
    for (let i = 0; i < n; i++) chars += String.fromCharCode(48 + line[i]);
    cacheKey = keyId + '|' + chars;
    const hit = ctx.cache.get(cacheKey);
    if (hit) { ctx.work += n * 2; return hit; }
  }
  ctx.work += n * (k + 2) * 3;
  const prefE = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) prefE[i + 1] = prefE[i] + (line[i] === E ? 1 : 0);
  const canEmpty = (i) => line[i] !== F;
  const blockFits = (s, j) => {
    const b = clue[j];
    if (s + b > n) return false;
    if (prefE[s + b] - prefE[s] > 0) return false;
    if (s + b < n && line[s + b] === F) return false;
    return true;
  };
  const stride = k + 1;
  const f = new Uint8Array((n + 1) * stride);
  const g = new Uint8Array((n + 1) * stride);
  f[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    f[i * stride + k] = canEmpty(i) && f[(i + 1) * stride + k] ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      if (canEmpty(i) && f[(i + 1) * stride + j]) ok = 1;
      else if (blockFits(i, j)) {
        const np = i + clue[j];
        ok = np === n ? (j + 1 === k ? 1 : 0) : f[(np + 1) * stride + j + 1];
      }
      f[i * stride + j] = ok;
    }
  }
  if (!f[0]) return { ok: false, forced: null };
  g[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= k; j++) {
      if (!g[i * stride + j]) continue;
      if (canEmpty(i)) g[(i + 1) * stride + j] = 1;
      if (j < k && blockFits(i, j)) {
        const np = i + clue[j];
        if (np === n) g[n * stride + j + 1] = 1;
        else g[(np + 1) * stride + j + 1] = 1;
      }
    }
  }
  const canE = new Uint8Array(n);
  const canF = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    if (!canEmpty(i)) continue;
    for (let j = 0; j <= k; j++) {
      if (g[i * stride + j] && f[(i + 1) * stride + j]) { canE[i] = 1; break; }
    }
    if (canE[i]) continue;
    // Cell i as the separator right after block j-1 ends at i.
    for (let j = 1; j <= k; j++) {
      const s = i - clue[j - 1];
      if (s >= 0 && g[s * stride + j - 1] && blockFits(s, j - 1) && f[(i + 1) * stride + j]) {
        canE[i] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!g[s * stride + j] || !blockFits(s, j)) continue;
      const np = s + b;
      const suf = np === n ? j + 1 === k : f[(np + 1) * stride + j + 1] === 1;
      if (suf) for (let i = s; i < np; i++) canF[i] = 1;
    }
  }
  const forced = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    if (!canE[i] && !canF[i]) return { ok: false, forced: null };
    if (canF[i] && !canE[i]) forced[i] = F;
    else if (canE[i] && !canF[i]) forced[i] = E;
  }
  const CAP = 100000;
  const cnt = new Int32Array((n + 1) * stride);
  cnt[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    cnt[i * stride + k] = canEmpty(i) ? cnt[(i + 1) * stride + k] : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = canEmpty(i) ? cnt[(i + 1) * stride + j] : 0;
      if (blockFits(i, j)) {
        const np = i + clue[j];
        v += np === n ? (j + 1 === k ? 1 : 0) : cnt[(np + 1) * stride + j + 1];
      }
      cnt[i * stride + j] = v > CAP ? CAP : v;
    }
  }
  const starts = [];
  for (let j = 0; j < k; j++) {
    const list = [];
    const b = clue[j];
    for (let s0 = 0; s0 + b <= n; s0++) {
      if (!g[s0 * stride + j] || !blockFits(s0, j)) continue;
      const np = s0 + b;
      const suf = np === n ? j + 1 === k : f[(np + 1) * stride + j + 1] === 1;
      if (suf) list.push(s0);
    }
    starts.push(list);
  }
  const result = { ok: true, forced, count: cnt[0], starts, f, stride };
  if (cacheKey !== null) {
    if (ctx.cache.size > 300000) ctx.cache.clear();
    ctx.cache.set(cacheKey, result);
  }
  return result;
}


// Fast forced-only line solver with scratch buffers (propagation hot path).
const _prefE = new Int32Array(256);
const _f = new Uint8Array(257 * 64);
const _g = new Uint8Array(257 * 64);
const _canE = new Uint8Array(256);
const _canF = new Uint8Array(256);
function forcedOnly(line, clue, ctx, id) {
  const n = line.length;
  const k = clue.length;
  let key = null;
  if (ctx.cacheF) {
    let chars = '';
    for (let i = 0; i < n; i++) chars += String.fromCharCode(48 + line[i]);
    key = id + '|' + chars;
    const hit = ctx.cacheF.get(key);
    if (hit) { ctx.work += n; return hit; }
  }
  ctx.work += n * (k + 2) * 2;
  const prefE = _prefE, f = _f, g = _g, canE = _canE, canF = _canF;
  prefE[0] = 0;
  for (let i = 0; i < n; i++) prefE[i + 1] = prefE[i] + (line[i] === E ? 1 : 0);
  const stride = k + 1;
  const blockFits = (s0, j) => {
    const b = clue[j];
    if (s0 + b > n) return false;
    if (prefE[s0 + b] - prefE[s0] > 0) return false;
    if (s0 + b < n && line[s0 + b] === F) return false;
    return true;
  };
  for (let i = 0; i <= n; i++) for (let j = 0; j <= k; j++) { f[i * stride + j] = 0; g[i * stride + j] = 0; }
  f[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    f[i * stride + k] = line[i] !== F && f[(i + 1) * stride + k] ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      if (line[i] !== F && f[(i + 1) * stride + j]) ok = 1;
      else if (blockFits(i, j)) {
        const np = i + clue[j];
        ok = np === n ? (j + 1 === k ? 1 : 0) : f[(np + 1) * stride + j + 1];
      }
      f[i * stride + j] = ok;
    }
  }
  if (!f[0]) {
    const res = { ok: false, forced: null };
    if (key !== null) ctx.cacheF.set(key, res);
    return res;
  }
  g[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= k; j++) {
      if (!g[i * stride + j]) continue;
      if (line[i] !== F) g[(i + 1) * stride + j] = 1;
      if (j < k && blockFits(i, j)) {
        const np = i + clue[j];
        if (np === n) g[n * stride + j + 1] = 1;
        else g[(np + 1) * stride + j + 1] = 1;
      }
    }
  }
  for (let i = 0; i < n; i++) { canE[i] = 0; canF[i] = 0; }
  for (let i = 0; i < n; i++) {
    if (line[i] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (g[i * stride + j] && f[(i + 1) * stride + j]) { canE[i] = 1; break; }
    }
    if (canE[i]) continue;
    for (let j = 1; j <= k; j++) {
      const s0 = i - clue[j - 1];
      if (s0 >= 0 && g[s0 * stride + j - 1] && blockFits(s0, j - 1) && f[(i + 1) * stride + j]) { canE[i] = 1; break; }
    }
  }
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s0 = 0; s0 + b <= n; s0++) {
      if (!g[s0 * stride + j] || !blockFits(s0, j)) continue;
      const np = s0 + b;
      const suf = np === n ? j + 1 === k : f[(np + 1) * stride + j + 1] === 1;
      if (suf) for (let i = s0; i < np; i++) canF[i] = 1;
    }
  }
  const forced = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    if (!canE[i] && !canF[i]) {
      const res = { ok: false, forced: null };
      if (key !== null) ctx.cacheF.set(key, res);
      return res;
    }
    if (canF[i] && !canE[i]) forced[i] = F;
    else if (canE[i] && !canF[i]) forced[i] = E;
  }
  const res = { ok: true, forced };
  if (key !== null) {
    if (ctx.cacheF.size > 300000) ctx.cacheF.clear();
    ctx.cacheF.set(key, res);
  }
  return res;
}

function propagate(p, grid, ctx, seeds, limit) {
  const { W, H, rows, cols } = p;
  const L = H + W;
  const inq = new Uint8Array(L);
  const q = [];
  const push = (id) => { if (!inq[id]) { inq[id] = 1; q.push(id); } };
  if (seeds) seeds.forEach(push);
  else for (let i = 0; i < L; i++) push(i);
  const line = new Int8Array(Math.max(W, H));
  let head = 0;
  while (head < q.length) {
    if (ctx.work > limit) throw new Budget();
    const id = q[head++];
    inq[id] = 0;
    let n, clue;
    if (id < H) {
      n = W; clue = rows[id];
      for (let c = 0; c < W; c++) line[c] = grid[id * W + c];
    } else {
      const c = id - H;
      n = H; clue = cols[c];
      for (let r = 0; r < H; r++) line[r] = grid[r * W + c];
    }
    const res = forcedOnly(line.subarray(0, n), clue, ctx, id);
    if (!res.ok) return false;
    const forced = res.forced;
    for (let i = 0; i < n; i++) {
      const fv = forced[i];
      if (!fv) continue;
      const idx = id < H ? id * W + i : i * W + (id - H);
      if (grid[idx] === U) {
        grid[idx] = fv;
        push(id < H ? H + i : i);
      } else if (grid[idx] !== fv) return false;
    }
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) n++;
  return n;
}

function verify(p, grid) {
  const runs = (get, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === F) run++;
      else if (run) { out.push(run); run = 0; }
    }
    if (run) out.push(run);
    return out;
  };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < p.H; r++) if (!eq(runs((c) => grid[r * p.W + c], p.W), p.rows[r])) return false;
  for (let c = 0; c < p.W; c++) if (!eq(runs((r) => grid[r * p.W + c], p.H), p.cols[c])) return false;
  return true;
}

function unknownCounts(p, grid) {
  const rowU = new Int32Array(p.H);
  const colU = new Int32Array(p.W);
  for (let r = 0; r < p.H; r++)
    for (let c = 0; c < p.W; c++)
      if (grid[r * p.W + c] === U) { rowU[r]++; colU[c]++; }
  return { rowU, colU };
}

function lineCells(p, grid, id) {
  const n = id < p.H ? p.W : p.H;
  const line = new Int8Array(n);
  if (id < p.H) for (let c = 0; c < p.W; c++) line[c] = grid[id * p.W + c];
  else for (let r = 0; r < p.H; r++) line[r] = grid[r * p.W + (id - p.H)];
  return line;
}

function cellIndex(p, id, i) {
  return id < p.H ? id * p.W + i : i * p.W + (id - p.H);
}

function perpLine(p, id, i) {
  return id < p.H ? p.H + i : i;
}

function priors(p, grid) {
  const rowRatio = new Float64Array(p.H);
  const colRatio = new Float64Array(p.W);
  for (let r = 0; r < p.H; r++) {
    let filled = 0, unknown = 0;
    for (let c = 0; c < p.W; c++) {
      const v = grid[r * p.W + c];
      if (v === F) filled++; else if (v === U) unknown++;
    }
    const need = p.rows[r].reduce((a, b) => a + b, 0) - filled;
    rowRatio[r] = unknown ? need / unknown : 0;
  }
  for (let c = 0; c < p.W; c++) {
    let filled = 0, unknown = 0;
    for (let r = 0; r < p.H; r++) {
      const v = grid[r * p.W + c];
      if (v === F) filled++; else if (v === U) unknown++;
    }
    const need = p.cols[c].reduce((a, b) => a + b, 0) - filled;
    colRatio[c] = unknown ? need / unknown : 0;
  }
  const logOdds = new Float64Array(p.W * p.H);
  for (let r = 0; r < p.H; r++)
    for (let c = 0; c < p.W; c++) {
      const a = rowRatio[r], b = colRatio[c];
      const num = a * b;
      const den = num + (1 - a) * (1 - b);
      const pr = den > 0 ? num / den : 0.5;
      const cl = Math.min(0.98, Math.max(0.02, pr));
      logOdds[r * p.W + c] = Math.log(cl / (1 - cl));
    }
  return logOdds;
}

function enumeratePlacements(p, id, line, clue, dp, logOdds, ctx) {
  const n = line.length;
  const k = clue.length;
  const f = dp.f, stride = dp.stride;
  const prefE = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) prefE[i + 1] = prefE[i] + (line[i] === E ? 1 : 0);
  const canEmpty = (i) => line[i] !== F;
  const blockFits = (s, j) => {
    const b = clue[j];
    if (s + b > n) return false;
    if (prefE[s + b] - prefE[s] > 0) return false;
    if (s + b < n && line[s + b] === F) return false;
    return true;
  };
  const out = [];
  const cur = new Int8Array(n);
  const gen = (i, j) => {
    if (j === k) {
      if (f[i * stride + k]) {
        const pl = cur.slice();
        for (let x = i; x < n; x++) pl[x] = E;
        out.push(pl);
      }
      return;
    }
    if (blockFits(i, j)) {
      const np = i + clue[j];
      const suf = np === n ? j + 1 === k : f[(np + 1) * stride + j + 1] === 1;
      if (suf) {
        for (let x = i; x < np; x++) cur[x] = F;
        if (np < n) cur[np] = E;
        gen(np === n ? n : np + 1, j + 1);
      }
    }
    if (canEmpty(i) && f[(i + 1) * stride + j]) {
      cur[i] = E;
      gen(i + 1, j);
    }
  };
  gen(0, 0);
  ctx.work += out.length * n;
  const scored = out.map((pl) => {
    let score = 0;
    for (let i = 0; i < n; i++) if (pl[i] === F) score += logOdds[cellIndex(p, id, i)];
    return { pl, score };
  });
  scored.sort((a, b) => b.score - a.score);
  return scored.map((x) => x.pl);
}

const ENUM_LIMIT = 50;

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function puzzleSeed(p, restart) {
  let h = 2166136261 >>> 0;
  const mix = (v) => { h ^= v & 0xff; h = Math.imul(h, 16777619); };
  mix(p.W); mix(p.H); mix(restart);
  for (const clue of p.rows) for (const v of clue) mix(v);
  for (const clue of p.cols) for (const v of clue) mix(v);
  return h >>> 0;
}

function probeLine(p, grid, ctx) {
  const nodeCap = ctx.work + 8000000;
  let dirtyRows = null; // null = all rows/cols dirty
  let bestCell = -1, bestOrder = [F, E];
  for (let round = 0; round < 8; round++) {
    if (countUnknown(grid) === 0) return { status: 'solved' };
    const before = grid.slice();
    let candidates = [];
    if (dirtyRows === null) {
      for (let i = 0; i < grid.length; i++) if (grid[i] === U) candidates.push(i);
    } else {
      const seen = new Uint8Array(grid.length);
      for (const r of dirtyRows.rows) for (let c = 0; c < p.W; c++) { const i = r * p.W + c; if (grid[i] === U && !seen[i]) { seen[i] = 1; candidates.push(i); } }
      for (const c of dirtyRows.cols) for (let r = 0; r < p.H; r++) { const i = r * p.W + c; if (grid[i] === U && !seen[i]) { seen[i] = 1; candidates.push(i); } }
      candidates.sort((a, b) => a - b);
    }
    let changed = false;
    let roundBestScore = -1;
    const { rowU, colU } = unknownCounts(p, grid);
    candidates.sort((a, b) => (rowU[Math.floor(a / p.W)] + colU[a % p.W]) - (rowU[Math.floor(b / p.W)] + colU[b % p.W]) || a - b);
    for (const idx of candidates) {
      if (ctx.work > nodeCap) break;
      if (grid[idx] !== U) continue;
      const r = Math.floor(idx / p.W), c = idx % p.W;
      const seeds = [r, p.H + c];
      const limit = Math.min(ctx.budget, ctx.work + 400000);
      const gF = grid.slice(); gF[idx] = F;
      let okF; try { okF = propagate(p, gF, ctx, seeds, limit); } catch (e) { if (e instanceof Budget) { okF = true; } else throw e; }
      if (!okF) {
        grid[idx] = E;
        if (!propagate(p, grid, ctx, seeds, ctx.budget)) return { status: 'contra' };
        changed = true;
        continue;
      }
      const gE = grid.slice(); gE[idx] = E;
      let okE; try { okE = propagate(p, gE, ctx, seeds, limit); } catch (e) { if (e instanceof Budget) { okE = true; } else throw e; }
      if (!okE) {
        grid[idx] = F;
        if (!propagate(p, grid, ctx, seeds, ctx.budget)) return { status: 'contra' };
        changed = true;
        continue;
      }
      let fF = 0, fE = 0, inter = 0;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== U) continue;
        if (gF[i] !== U) fF++;
        if (gE[i] !== U) fE++;
        if (gF[i] !== U && gF[i] === gE[i]) inter++;
      }
      if (inter > 0) {
        for (let i = 0; i < grid.length; i++) if (grid[i] === U && gF[i] !== U && gF[i] === gE[i]) grid[i] = gF[i];
        if (!propagate(p, grid, ctx, null, ctx.budget)) return { status: 'contra' };
        changed = true;
        continue;
      }
      const score = Math.min(fF, fE) * 1000 + fF + fE;
      if (score > roundBestScore) { roundBestScore = score; bestCell = idx; bestOrder = fF >= fE ? [F, E] : [E, F]; }
    }
    if (!changed || ctx.work > nodeCap) break;
    const rows = new Set(), cols = new Set();
    for (let i = 0; i < grid.length; i++) if (before[i] !== grid[i]) { rows.add(Math.floor(i / p.W)); cols.add(i % p.W); }
    dirtyRows = { rows, cols };
  }
  if (countUnknown(grid) === 0) return { status: 'solved' };
  if (bestCell === -1 || grid[bestCell] !== U) {
    // fall back: first unknown cell
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) { bestCell = i; break; }
    bestOrder = [F, E];
  }
  return { status: 'branch', cell: bestCell, order: bestOrder };
}

function search(p, grid0, ctx) {
  const stack = [grid0.slice()];
  let nodes = 0;
  while (stack.length > 0 && ctx.work <= ctx.budget) {
    const grid = stack.pop();
    nodes++;
    let pr;
    try { pr = probeLine(p, grid, ctx); }
    catch (e) { if (e instanceof Budget) return null; throw e; }
    if (pr.status === 'solved') return grid;
    if (pr.status === 'contra') continue;
    const idx = pr.cell;
    const r = Math.floor(idx / p.W), c = idx % p.W;
    for (let k = pr.order.length - 1; k >= 0; k--) {
      const g = grid.slice();
      g[idx] = pr.order[k];
      if (propagate(p, g, ctx, [r, p.H + c], ctx.budget)) stack.push(g);
    }
  }
  return null;
}

function solvePuzzle(p, budget, startGrid) {
  const ctx = { work: 0, budget, cache: new Map(), cacheF: new Map() };
  const grid = startGrid ? startGrid.slice() : new Int8Array(p.W * p.H);
  try {
    if (!propagate(p, grid, ctx, null, ctx.budget)) return { grid, solved: false, work: ctx.work };
    if (countUnknown(grid) === 0) return { grid, solved: verify(p, grid), work: ctx.work };
    const res = search(p, grid, ctx);
    if (res) return { grid: res, solved: verify(p, res), work: ctx.work };
    return { grid, solved: false, work: ctx.work };
  } catch (e) {
    if (e instanceof Budget) return { grid, solved: false, work: ctx.work };
    throw e;
  }
}


const ids = readdirSync(I).sort().filter((id) => existsSync(join(I, id, 'puzzle.txt')));
const puzzles = ids.map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const order = puzzles.slice().sort((a, b) => a.p.W * a.p.H - b.p.W * b.p.H);
const results = new Map();
let remaining = TOTAL_WORK;
order.forEach(({ id, p }, idx) => {
  const w = Math.pow(p.W * p.H, 1.3);
  const wSum = order.slice(idx).reduce((a, q) => a + Math.pow(q.p.W * q.p.H, 1.3), 0);
  const budget = Math.max(1000000, Math.floor(remaining * (w / wSum)));
  const res = solvePuzzle(p, budget);
  results.set(id, res);
  remaining -= Math.min(res.work ?? budget, remaining);
});

for (const { id, p } of puzzles) {
  const { grid } = results.get(id);
  const rows = [];
  for (let r = 0; r < p.H; r++) {
    let row = '';
    for (let c = 0; c < p.W; c++) row += grid[r * p.W + c] === F ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
