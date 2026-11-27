// A faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// Same patch for every input, by the rule in the kit's RULES.txt: the common
// prefix of lines is kept, then the common suffix of the lines left; between
// them Myers's greedy search from the first lines, keeping on each diagonal
// the path reaching furthest into the old text, the deletion winning when a
// deletion and an insertion reach the same point, never moving past either
// text's end, pruning no edge diagonal, and following every run of equal
// lines as far as it goes; the first path to reach both ends is the script.
// The patch then lists hunks of 3 kept lines around each change run, runs at
// most 6 kept lines apart sharing a hunk, deletions before insertions, and a
// bare last line written with a newline plus a "%" line.
//
// Speed comes from three changes over the reference shape:
//  - every line is interned once (old and new share ids), so the search
//    compares small integers instead of strings;
//  - the search keeps its furthest-x table in flat Int32Array rows, one
//    entry per (depth, diagonal), instead of a linked path object per step;
//  - the edit script is recovered by backtracking that table, which
//    re-derives the same tie-break at every step, instead of carrying each
//    path's whole history forward.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DEL = 1;
const INS = 2;

const OP = ['=', '-', '+'];

/** Split a text into lines after every '\n'; a last line without '\n' is a line too. */
function splitLines(text) {
  const parts = text.split('\n');
  const n = parts.length;
  const lines = new Array(n);
  for (let i = 0; i < n - 1; i++) lines[i] = parts[i] + '\n';
  if (parts[n - 1] !== '') lines[n - 1] = parts[n - 1];
  else lines.length = n - 1;
  return lines;
}

/**
 * The edit runs of the middle (after prefix/suffix trim): a flat array of
 * [kind, count] pairs, kind 0 keep / 1 delete / 2 insert, in order.
 * A and B hold interned line ids; the middle is A[a0 .. a0+n2), B[b0 .. b0+m2).
 */
function diffRuns(A, B, a0, b0, n2, m2) {
  const out = [];
  if (n2 === 0) {
    if (m2 > 0) out.push(INS, m2);
    return out;
  }
  if (m2 === 0) {
    out.push(DEL, n2);
    return out;
  }
  const aEnd = a0 + n2;
  const bEnd = b0 + m2;

  // V rows, triangular: row d holds d+1 entries at d*(d+1)/2 + (k+d)/2, the
  // furthest old-line count reached on diagonal k after d edits and its
  // snake; -1 means no path on that diagonal at that depth.
  let cap = 1 << 20;
  let V = new Int32Array(cap);

  // Sentinels past each middle's end, so a snake stops on its compare
  // alone with no bounds checks: the two sentinels differ, and no line id
  // equals either. Restored below, before backtracking.
  const saveA = A[aEnd];
  const saveB = B[bEnd];
  A[aEnd] = -1;
  B[bEnd] = -2;

  // Depth 0: one snake from the first lines.
  let ai = a0;
  let bi = b0;
  while (A[ai] === B[bi]) {
    ai++;
    bi++;
  }
  V[0] = ai - a0;
  let D = -1;
  if (ai - a0 === n2 && bi - b0 === m2) {
    D = 0;
  } else {
    outer: for (let d = 1; ; d++) {
      const need = ((d + 1) * (d + 2)) / 2;
      if (need > cap) {
        let nc = cap;
        while (nc < need) nc *= 2;
        const nv = new Int32Array(nc);
        nv.set(V);
        V = nv;
        cap = nc;
      }
      const base = (d * (d + 1)) / 2;
      const prev = ((d - 1) * d) / 2;
      // j = 0..d walks diagonal k = 2j - d. This diagonal's two candidates
      // are V[prev + j - 1] (deletion, from k - 1) and V[prev + j]
      // (insertion, from k + 1); the insertion of one step is the deletion
      // of the next, so one read carries both. The diagonal is written at
      // V[base + j].
      // One step, as a macro-free block: kept inline twice below (j, j+1)
      // so two diagonals run with independent loads in flight.
      let add = V[prev];
      let rem = -1;
      for (let j = 0, k = -d; j <= d; j++, k += 2) {
        const curAdd = j < d ? add : -1;
        // A deletion is a candidate while the old text has a line left on
        // that diagonal; an insertion while the new text has one left.
        // Deletion wins when both reach the same point into the old text.
        const canRem = rem !== -1 && rem < n2;
        const canAdd = curAdd !== -1 && curAdd - k <= m2;
        if (!canRem && !canAdd) {
          V[base + j] = -1;
        } else {
          let nx;
          if (canRem && (!canAdd || rem + 1 >= curAdd)) nx = rem + 1;
          else nx = curAdd;
          let ny = nx - k;
          ai = a0 + nx;
          bi = b0 + ny;
          while (A[ai] === B[bi]) {
            ai++;
            bi++;
          }
          nx = ai - a0;
          ny = bi - b0;
          V[base + j] = nx;
          if (nx === n2 && ny === m2) {
            D = d;
            break outer;
          }
        }
        rem = add;
        add = V[prev + j + 1];
        j++;
        k += 2;
        if (j > d) break;
        const curAdd2 = j < d ? add : -1;
        const canRem2 = rem !== -1 && rem < n2;
        const canAdd2 = curAdd2 !== -1 && curAdd2 - k <= m2;
        if (!canRem2 && !canAdd2) {
          V[base + j] = -1;
        } else {
          let nx;
          if (canRem2 && (!canAdd2 || rem + 1 >= curAdd2)) nx = rem + 1;
          else nx = curAdd2;
          let ny = nx - k;
          ai = a0 + nx;
          bi = b0 + ny;
          while (A[ai] === B[bi]) {
            ai++;
            bi++;
          }
          nx = ai - a0;
          ny = bi - b0;
          V[base + j] = nx;
          if (nx === n2 && ny === m2) {
            D = d;
            break outer;
          }
        }
        rem = add;
        add = V[prev + j + 1];
      }
    }
  }
  A[aEnd] = saveA;
  B[bEnd] = saveB;

  // Backtrack from the end, re-deriving each step's tie-break from the table.
  const segKind = [];
  const segCount = [];
  let cx = n2;
  let cy = m2;
  for (let d = D; d >= 1; d--) {
    const k = cx - cy;
    const prev = ((d - 1) * d) / 2;
    const j = (k + d) >> 1;
    const rem = j > 0 ? V[prev + j - 1] : -1;
    const add = j < d ? V[prev + j] : -1;
    const canRem = rem !== -1 && rem < n2;
    const canAdd = add !== -1 && add - k <= m2;
    let xs;
    let ys;
    let isDel;
    if (canRem && (!canAdd || rem + 1 >= add)) {
      isDel = true;
      xs = rem + 1;
    } else {
      isDel = false;
      xs = add;
    }
    ys = xs - k;
    const snake = cx - xs;
    if (snake > 0) {
      segKind.push(KEEP);
      segCount.push(snake);
    }
    segKind.push(isDel ? DEL : INS);
    segCount.push(1);
    if (isDel) {
      cx = xs - 1;
      cy = ys;
    } else {
      cx = xs;
      cy = ys - 1;
    }
  }
  if (cx > 0) {
    segKind.push(KEEP);
    segCount.push(cx);
  }
  // Reverse the segments and merge neighbours of one kind.
  for (let i = segKind.length - 1; i >= 0; i--) {
    const kd = segKind[i];
    const ct = segCount[i];
    const L = out.length;
    if (L >= 2 && out[L - 2] === kd) out[L - 1] += ct;
    else out.push(kd, ct);
  }
  return out;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? OP[op] + line : OP[op] + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input: { old, new }, two strings. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = splitLines(input.old);
  const b = splitLines(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every line once, old and new sharing ids. Each array has one
  // spare slot past its end, which diffRuns uses for a snake sentinel.
  const ids = new Map();
  const A = new Int32Array(n + 1);
  const B = new Int32Array(m + 1);
  let next = 0;
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = next++;
      ids.set(s, id);
    }
    A[i] = id;
  }
  for (let j = 0; j < m; j++) {
    const s = b[j];
    let id = ids.get(s);
    if (id === undefined) {
      id = next++;
      ids.set(s, id);
    }
    B[j] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const mid = diffRuns(A, B, prefix, prefix, n - prefix - suffix, m - prefix - suffix);

  // The full run list: prefix keep, middle runs, suffix keep.
  const runs = [];
  if (prefix > 0) runs.push(KEEP, prefix);
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DEL) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DEL, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INS, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
