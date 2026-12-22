/** Line-level change marks of a text against a base version, as shown in an editor gutter. */

export type LineMark = "added" | "modified" | "deleted";

/** 1-based line number of the current text → its mark. A deletion is marked on the line after it. */
export type LineMarks = ReadonlyMap<number, LineMark>;

type Hunk = { readonly start: number; readonly added: number; readonly deleted: number };

const commonPrefix = (a: readonly string[], b: readonly string[]): number => {
  const limit = Math.min(a.length, b.length);
  let i = 0;
  while (i < limit && a[i] === b[i]) i++;
  return i;
};

const commonSuffix = (a: readonly string[], b: readonly string[], prefix: number): number => {
  const limit = Math.min(a.length, b.length) - prefix;
  let i = 0;
  while (i < limit && a[a.length - 1 - i] === b[b.length - 1 - i]) i++;
  return i;
};

/** Longest-common-subsequence lengths: `at(i, j)` = LCS length of `a[i..]` and `b[j..]`. */
type LcsTable = { readonly at: (i: number, j: number) => number };

const lcsTable = (a: readonly string[], b: readonly string[]): LcsTable => {
  const width = b.length + 1;
  const cells = new Int32Array((a.length + 1) * width);
  const at = (i: number, j: number): number => cells[i * width + j] ?? 0;
  for (let i = a.length - 1; i >= 0; i--)
    for (let j = b.length - 1; j >= 0; j--)
      cells[i * width + j] = a[i] === b[j] ? at(i + 1, j + 1) + 1 : Math.max(at(i + 1, j), at(i, j + 1));
  return { at };
};

/** Hunks of the middle part; `start` is the 0-based index into `b` (the current text). */
const hunksOf = (a: readonly string[], b: readonly string[], offset: number): readonly Hunk[] => {
  const table = lcsTable(a, b);
  const hunks: Hunk[] = [];
  let i = 0, j = 0, deleted = 0, added = 0, start = 0;
  const flush = () => {
    if (added > 0 || deleted > 0) hunks.push({ start: offset + start, added, deleted });
    added = 0; deleted = 0;
  };
  while (i < a.length || j < b.length) {
    if (i < a.length && j < b.length && a[i] === b[j]) { flush(); i++; j++; continue; }
    if (added === 0 && deleted === 0) start = j;
    if (j < b.length && (i === a.length || table.at(i, j + 1) >= table.at(i + 1, j))) { added++; j++; }
    else { deleted++; i++; }
  }
  flush();
  return hunks;
};

const marksOfHunk = (hunk: Hunk, lineCount: number): readonly (readonly [number, LineMark])[] => {
  if (hunk.added === 0) return [[Math.min(hunk.start + 1, lineCount), "deleted"]];
  const mark: LineMark = hunk.deleted > 0 ? "modified" : "added";
  return Array.from({ length: hunk.added }, (_, k) => [hunk.start + k + 1, mark] as const);
};

export const lineMarks = (base: string, current: string): LineMarks => {
  const a = base.split("\n");
  const b = current.split("\n");
  const prefix = commonPrefix(a, b);
  const suffix = commonSuffix(a, b, prefix);
  const hunks = hunksOf(a.slice(prefix, a.length - suffix), b.slice(prefix, b.length - suffix), prefix);
  return new Map(hunks.flatMap((h) => marksOfHunk(h, b.length)));
};
