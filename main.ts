// Nonogram solver: DP line solving + probing + DFS. Deterministic, no clock.
// Grid cells: 0 unknown, 1 filled, 2 empty.
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
let W, H, rows, cols;
let work = 0;
let totalWork = 0;
const GLOBAL_CAP = 700000;
let CAP = 250000; // per-phase work cap

// Scratch reused across calls (single-threaded, sequential use only).
const fwd = new Uint8Array(40 * 81);
const bwd = new Uint8Array(40 * 82);
const eb = new Int32Array(81);
const fb = new Int32Array(81);
const noE = (a, b) => eb[b] - eb[a] === 0;
const noF = (a, b) => fb[b] - fb[a] === 0;
function pre(line) {
  for (let i = 0; i < line.length; i++) {
    eb[i + 1] = eb[i] + (line[i] === E ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === F ? 1 : 0);
  }
}
const canE = new Uint8Array(80);
const mark = new Int32Array(81);
const rD = new Uint8Array(80);
const cD = new Uint8Array(80);
const rB = new Int8Array(80);
const rO = new Int8Array(80);
const cB = new Int8Array(80);
const cO = new Int8Array(80);
let rBv, rOv, cBv, cOv; // length-correct views, set per instance

// One line solved exactly: forced cells into `out`, false on contradiction.
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  pre(line);
  fwd.fill(0);
  bwd.fill(0);
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < L; c++) {
    canE[c] = 0;
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canE[c] = 1;
        break;
      }
    }
  }
  for (let c = 0; c <= L; c++) mark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(grid) {
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// Propagate to a fixed point. r0/c0 seed only that row/col dirty (trial use);
// default -1 dirties everything. Returns 'solved' | 'stuck' | 'bad'.
function propagate(grid, r0 = -1, c0 = -1) {
  for (let y = 0; y < H; y++) rD[y] = r0 < 0 ? 1 : 0;
  for (let x = 0; x < W; x++) cD[x] = c0 < 0 ? 1 : 0;
  if (r0 >= 0) rD[r0] = 1;
  if (c0 >= 0) cD[c0] = 1;
  for (let more = true; more; ) {
    more = false;
    if (work > CAP) return 'stuck';
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rBv[x] = grid[y * W + x];
        if (rBv[x] === U) unk++;
      }
      if (unk === 0) continue;
      if (++work > CAP || ++totalWork > GLOBAL_CAP) return 'stuck';
      if (!solveLine(rBv, rows[y], rOv)) return 'bad';
      for (let x = 0; x < W; x++) {
        if (rOv[x] !== rBv[x]) {
          grid[y * W + x] = rOv[x];
          cD[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        cBv[y] = grid[y * W + x];
        if (cBv[y] === U) unk++;
      }
      if (unk === 0) continue;
      if (++work > CAP || ++totalWork > GLOBAL_CAP) return 'stuck';
      if (!solveLine(cBv, cols[x], cOv)) return 'bad';
      for (let y = 0; y < H; y++) {
        if (cOv[y] !== cBv[y]) {
          grid[y * W + x] = cOv[y];
          rD[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(grid) ? 'solved' : 'bad';
}

const cnt = new Float64Array(40 * 81);
// Number of placements of `line` vs `clue`, capped at 1e15.
function countLine(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  pre(line);
  for (let i = 0; i <= L; i++) cnt[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== F ? cnt[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        v += j === 1 ? cnt[s] : s >= 1 && line[s - 1] !== F ? cnt[prev + s - 1] : 0;
      }
      cnt[base + i] = v > 1e15 ? 1e15 : v;
    }
  }
  return cnt[k * W1 + L];
}

const cntB = new Float64Array(41 * 81);
const fl = new Float64Array(80);
const bl = new Int8Array(80);
// Cell index (0..L-1) of the unknown cell whose fill-fraction is closest to 1/2.
function bestSplitCell(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const total = countLine(line, clue);
  for (let j = 1; j <= k + 1; j++) cntB[j * W1 + L] = j > k ? 1 : 0;
  for (let i = 0; i <= L; i++) cntB[(k + 1) * W1 + i] = noF(i, L) ? 1 : 0;
  for (let j = k; j >= 1; j--) {
    const len = clue[j - 1];
    const base = j * W1;
    const nxt = (j + 1) * W1;
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== F ? cntB[base + i + 1] : 0;
      const e = i + len;
      if (noE(i, e)) {
        if (e >= L) v += j === k ? 1 : 0;
        else if (line[e] !== F) v += cntB[nxt + e + 1];
      }
      cntB[base + i] = v > 1e15 ? 1e15 : v;
    }
  }
  for (let c = 0; c < L; c++) fl[c] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = s === 0 ? (j === 1 ? 1 : 0) : line[s - 1] !== F ? cnt[(j - 1) * W1 + s - 1] : 0;
      if (!left) continue;
      let right;
      const e = s + len;
      if (j === k) right = noF(e, L) ? 1 : 0;
      else if (e >= L) right = 0;
      else right = line[e] !== F ? cntB[(j + 1) * W1 + e + 1] : 0;
      if (!right) continue;
      const w = left * right;
      for (let c = s; c < s + len; c++) fl[c] += w;
    }
  }
  let bestC = -1;
  let bestD = Infinity;
  for (let c = 0; c < L; c++) {
    if (line[c] !== U) continue;
    const d = Math.abs(fl[c] / total - 0.5);
    if (d < bestD) {
      bestD = d;
      bestC = c;
    }
  }
  return bestC;
}

// Branch cell: in the line with fewest placements, the cell whose fill
// fraction is closest to 1/2 (max information split).
function branchCell(grid) {
  let bestN = Infinity;
  let bestClue = null;
  let bestIsRow = false;
  let bestIdx = 0;
  const line = new Int8Array(80);
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) {
      line[x] = grid[y * W + x];
      if (line[x] === U) n++;
    }
    if (n === 0) continue;
    const c = countLine(line.subarray(0, W), rows[y]);
    if (c < bestN) {
      bestN = c;
      bestClue = rows[y];
      bestIsRow = true;
      bestIdx = y;
      for (let x = 0; x < W; x++) bl[x] = line[x];
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) {
      line[y] = grid[y * W + x];
      if (line[y] === U) n++;
    }
    if (n === 0) continue;
    const c = countLine(line.subarray(0, H), cols[x]);
    if (c < bestN) {
      bestN = c;
      bestClue = cols[x];
      bestIsRow = false;
      bestIdx = x;
      for (let y = 0; y < H; y++) bl[y] = line[y];
    }
  }
  if (!bestClue) return -1;
  const len = bestIsRow ? W : H;
  const c = bestSplitCell(bl.subarray(0, len), bestClue);
  if (c < 0) return -1;
  return bestIsRow ? bestIdx * W + c : c * W + bestIdx;
}


// One trial: cell set to v, propagated from its row/col only.
function trial(grid, cell, v) {
  const g = grid.slice();
  g[cell] = v;
  return { g, s: propagate(g, (cell / W) | 0, cell % W) };
}

// Probing: try every unknown cell both ways; rule out contradictions,
// keep what both trials agree on. Mutates grid.
function probe(grid) {
  let s = propagate(grid);
  if (s !== 'stuck') return s;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== U) continue;
      const a = trial(grid, cell, F);
      if (a.s === 'solved') {
        grid.set(a.g);
        return 'solved';
      }
      const b = trial(grid, cell, E);
      if (b.s === 'solved') {
        grid.set(b.g);
        return 'solved';
      }
      if (a.s === 'bad' && b.s === 'bad') return 'bad';
      let ch = false;
      if (a.s === 'bad') {
        grid.set(b.g);
        ch = true;
      } else if (b.s === 'bad') {
        grid.set(a.g);
        ch = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && a.g[i] !== U && a.g[i] === b.g[i]) {
            grid[i] = a.g[i];
            ch = true;
          }
        }
        if (ch) {
          s = propagate(grid);
          if (s !== 'stuck') return s;
        }
      }
      if (ch) moved = true;
    }
  }
  return 'stuck';
}

let nodes = 0, sinceBP = 0;
let NODE_CAP = 1500; // per DFS round
let BP_EVERY = 200, BP_ITERS = 4; // BP refresh policy (set per phase)
function dfs(grid) {
  nodes++;
  if (nodes > NODE_CAP) return null;
  if (totalWork > GLOBAL_CAP) return null;
  const s = propagate(grid);
  if (s === 'bad') return null;
  if (s === 'solved') return grid;
  if (work > CAP) return null;
  if (sinceBP >= BP_EVERY) {
    if (!runBP(grid, BP_ITERS)) return null;
    refreshRank(grid);
    sinceBP = 0;
  }
  let cell = -1;
  for (const c of bpRank) if (grid[c] === U) { cell = c; break; }
  if (cell < 0) {
    if (!runBP(grid, BP_ITERS)) return null;
    refreshRank(grid);
    sinceBP = 0;
    for (const c of bpRank) if (grid[c] === U) { cell = c; break; }
    if (cell < 0) return null;
  }
  sinceBP++;
  const first = bpMarg[cell] > 0.5 ? F : E;
  for (const v of [first, 3 - first]) {
    const g = grid.slice();
    g[cell] = v;
    const r = dfs(g);
    if (r) return r;
    if (work > CAP) return null;
  }
  return null;
}
// ---------- Belief propagation (weighted line DP) ----------
// Scratch for weighted DP.
const fwdW = new Float64Array(41 * 81);
const bwdW = new Float64Array(41 * 82);
// lineMsg(wF, wE, clue, outF): P(cell filled | line constraint + incoming weights).
// Returns false on contradiction (no placement has nonzero weight).
function lineMsg(wF, wE, clue, outF) {
  work += 3; totalWork += 3;
  const L = wF.length, k = clue.length, W1 = L + 1;
  // prefix products of wF for block weights (log/exp: numerically stable)
  const pre = new Float64Array(L + 1);
  for (let i = 0; i < L; i++) pre[i + 1] = pre[i] + Math.log(Math.max(wF[i], 1e-300));
  const blockW = (s, e) => Math.exp(pre[e] - pre[s]);
  for (let i = 0; i <= L; i++) fwdW[i] = i === 0 ? 1 : fwdW[i - 1] * wE[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, prev = (j - 1) * W1;
    for (let i = 0; i <= L; i++) {
      let v = 0;
      if (i > 0) v = fwdW[base + i - 1] * wE[i - 1];
      const s = i - len;
      if (s >= 0) {
        const b = blockW(s, i);
        if (j === 1) v += b * fwdW[s];
        else if (s >= 1) v += b * wE[s - 1] * fwdW[prev + s - 1];
      }
      fwdW[base + i] = v;
    }
  }
  const total = fwdW[k * W1 + L];
  if (total === 0) return false;
  const W2 = L + 2;
  for (let i = L; i >= 0; i--) bwdW[k * W2 + i] = i === L ? 1 : bwdW[k * W2 + i + 1] * wE[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, nxt = (j + 1) * W2;
    for (let i = L; i >= 0; i--) {
      let v = 0;
      if (i < L) v = bwdW[base + i + 1] * wE[i];
      const e = i + len;
      if (e <= L) {
        const b = blockW(i, e);
        if (j === k - 1) v += b * bwdW[k * W2 + e];
        else if (e < L) v += b * wE[e] * bwdW[nxt + e + 1];
      }
      bwdW[base + i] = v;
    }
  }
  const fillW = new Float64Array(L);
  const empW = new Float64Array(L);
  for (let j = 0; j <= k; j++) {
    for (let c = 0; c < L; c++) empW[c] += fwdW[j * W1 + c] * wE[c] * bwdW[j * W2 + c + 1];
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const b = blockW(s, s + len);
      const left = j === 0 ? fwdW[s] : s >= 1 ? fwdW[j * W1 + s - 1] * wE[s - 1] : 0;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwdW[k * W2 + e] : e < L ? bwdW[(j + 1) * W2 + e + 1] * wE[e] : 0;
      if (!right) continue;
      const w = left * b * right;
      for (let c = s; c < s + len; c++) fillW[c] += w;
    }
  }
  for (let c = 0; c < L; c++) {
    const f = fillW[c], e = empW[c];
    outF[c] = f + e === 0 ? 0.5 : f / (f + e);
  }
  return true;
}

// BP messages (persistent across calls, warm-started).
let msgR, msgC, bpMarg, bpRank, prior;
const wFR = new Float64Array(80), wER = new Float64Array(80);
const outR = new Float64Array(80);
const clamp = (v) => (v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v);

// Run BP on `grid` (fixed cells are hard constraints). Returns false on contradiction.
function runBP(grid, iters) {
  for (let it = 0; it < iters; it++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i] === F) { wFR[x] = 1; wER[x] = 0; }
        else if (grid[i] === E) { wFR[x] = 0; wER[x] = 1; }
        else {
          const p = prior * msgC[i], q = (1 - prior) * (1 - msgC[i]);
          wFR[x] = clamp(p / (p + q)); wER[x] = 1 - wFR[x];
        }
      }
      if (!lineMsg(wFR.subarray(0, W), wER.subarray(0, W), rows[y], outR.subarray(0, W))) return false;
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i] !== U) { msgR[i] = grid[i] === F ? 1 : 0; continue; }
        const mf = outR[x] / wFR[x], me = (1 - outR[x]) / wER[x];
        msgR[i] = 0.5 * msgR[i] + 0.5 * clamp(mf / (mf + me));
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i] === F) { wFR[y] = 1; wER[y] = 0; }
        else if (grid[i] === E) { wFR[y] = 0; wER[y] = 1; }
        else {
          const p = prior * msgR[i], q = (1 - prior) * (1 - msgR[i]);
          wFR[y] = clamp(p / (p + q)); wER[y] = 1 - wFR[y];
        }
      }
      if (!lineMsg(wFR.subarray(0, H), wER.subarray(0, H), cols[x], outR.subarray(0, H))) return false;
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i] !== U) { msgC[i] = grid[i] === F ? 1 : 0; continue; }
        const mf = outR[y] / wFR[y], me = (1 - outR[y]) / wER[y];
        msgC[i] = 0.5 * msgC[i] + 0.5 * clamp(mf / (mf + me));
      }
    }
  }
  for (let i = 0; i < W * H; i++) {
    if (grid[i] === F) bpMarg[i] = 1;
    else if (grid[i] === E) bpMarg[i] = 0;
    else {
      const p = prior * msgR[i] * msgC[i], q = (1 - prior) * (1 - msgR[i]) * (1 - msgC[i]);
      bpMarg[i] = p / (p + q);
    }
  }
  return true;
}

function refreshRank(grid) {
  bpRank.length = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === U) bpRank.push(i);
  bpRank.sort((a, b) => Math.abs(bpMarg[b] - 0.5) - Math.abs(bpMarg[a] - 0.5));
}


const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TH = 0.99;
for (const id of readdirSync(I).sort()) {
  try { if (!statSync(join(I, id)).isDirectory()) continue; } catch { continue; }
  if (totalWork > GLOBAL_CAP) {
    const lines0 = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
    const [W0, H0] = lines0[0].split(' ').map(Number);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (('.').repeat(W0) + '\n').repeat(H0));
    continue;
  }
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  rows = lines.slice(1, 1 + H).map(clue);
  cols = lines.slice(1 + H, 1 + H + W).map(clue);
  rBv = rB.subarray(0, W); rOv = rO.subarray(0, W);
  cBv = cB.subarray(0, H); cOv = cO.subarray(0, H);
  work = 0; nodes = 0;
  let totF = 0; for (const r of rows) for (const b of r) totF += b;
  prior = totF / (W * H);
  msgR = new Float64Array(W * H).fill(0.5);
  msgC = new Float64Array(W * H).fill(0.5);
  bpMarg = new Float64Array(W * H).fill(0.5);
  bpRank = [];
  const g0 = new Int8Array(W * H);
  let grid = null;
  if (runBP(g0, 25)) {
    refreshRank(g0);
    // Decimation list sorted by confidence ascending (least confident first) for unfixing.
    const dec = [];
    for (let i = 0; i < W * H; i++) {
      if (bpMarg[i] > TH) dec.push({ c: i, v: F, conf: bpMarg[i] });
      else if (bpMarg[i] < 1 - TH) dec.push({ c: i, v: E, conf: 1 - bpMarg[i] });
    }
    dec.sort((a, b) => a.conf - b.conf);
    for (const d of dec) g0[d.c] = d.v;
    let unfixIdx = 0;
    let done = false;
    const rebuild = () => {
      g0.fill(U);
      for (let k = unfixIdx; k < dec.length; k++) g0[dec[k].c] = dec[k].v;
    };
    for (let round = 0; round < 6 && !done; round++) {
      rebuild();
      const s0 = propagate(g0);
      if (s0 === 'solved') { grid = g0; done = true; break; }
      if (s0 === 'bad') {
        const before = unfixIdx;
        unfixIdx = Math.min(dec.length, unfixIdx + 200);
        if (unfixIdx >= dec.length) break;
        continue;
      }
      const _savedCap = CAP; CAP = work + 30000; const sp = probe(g0); CAP = _savedCap;
      if (sp === 'solved') { grid = g0; done = true; break; }
      if (sp === 'bad') {
        const before = unfixIdx;
        unfixIdx = Math.min(dec.length, unfixIdx + 200);
        if (unfixIdx >= dec.length) break;
        continue;
      }
      const unkAfterProbe = g0.filter((v) => v === 0).length;
      if (unkAfterProbe > 1000) {
        break; // abort decimation loop, go to v2 fallback
      }
      nodes = 0; sinceBP = 0; refreshRank(g0);
      const r = dfs(g0);
      if (r) { grid = r; done = true; }
      else if (unkAfterProbe > 500) {
        break; // abort decimation loop, go to v2 fallback
      } else {
        const before = unfixIdx;
        unfixIdx = Math.min(dec.length, unfixIdx + 200);
        if (unfixIdx >= dec.length) break;
      }
    }
    if (!done && !grid) {
      work = 0; nodes = 0; sinceBP = 0; NODE_CAP = 3000; BP_EVERY = 40; BP_ITERS = 8;
      msgR.fill(0.5); msgC.fill(0.5);
      const g2 = new Int8Array(W * H);
      if (runBP(g2, 25)) {
        refreshRank(g2);
        grid = dfs(g2);
      }
    }
  }
  grid = grid ?? new Int8Array(W * H);
  const ok = grid.filter((v) => v === 0).length === 0 && verify(grid);
  const out = [];
  for (let y = 0; y < H; y++) { let s = ''; for (let x = 0; x < W; x++) s += grid[y * W + x] === F ? '#' : '.'; out.push(s); }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
