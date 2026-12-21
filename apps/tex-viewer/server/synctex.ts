import path from "node:path";
import type { PdfBox, PdfLocation, SourceLocation, SyncResult } from "../shared/types.ts";
import { buildDir, pdfPath, run } from "./compile.ts";

type Record = Readonly<{ [key: string]: string }>;

/** Parse the first "Key:value" block of synctex output. */
const parseRecord = (out: string): Record =>
  Object.fromEntries(
    out.split("\n")
      .map((l) => /^(\w+):(.*)$/.exec(l))
      .filter((m): m is RegExpExecArray => m !== null)
      .reduce<[string, string][]>((acc, m) => (acc.some(([k]) => k === m[1]) ? acc : [...acc, [m[1]!, m[2]!]]), []),
  );

const num = (r: Record, k: string): number | null => {
  const v = Number(r[k]);
  return r[k] !== undefined && Number.isFinite(v) ? v : null;
};

/** PDF point -> source line. */
export const pdfToSource = async (root: string, loc: PdfLocation): Promise<SyncResult<SourceLocation>> => {
  const { output } = await run("synctex", ["edit", "-o", `${loc.page}:${loc.x}:${loc.y}:${pdfPath(root)}`], root);
  const r = parseRecord(output);
  const input = r.Input;
  const line = num(r, "Line");
  if (!input || line === null) return { ok: false, error: "No source found" };
  const rel = path.relative(root, path.resolve(root, input));
  return { ok: true, value: { path: rel.endsWith(".tex") ? rel : `${rel}.tex`, line: Math.max(line, 1) } };
};

const SCAN_LINES = 80;

/** Source line -> PDF box. With `scan`, try following lines until one maps to the PDF. */
export const sourceToPdf = async (
  root: string, src: SourceLocation, column: number, scan = false,
): Promise<SyncResult<PdfBox>> => {
  const first = await sourceLineToPdf(root, src, column);
  if (first.ok || !scan) return first;
  for (let line = src.line + 1; line <= src.line + SCAN_LINES; line++) {
    const r = await sourceLineToPdf(root, { ...src, line }, 0);
    if (r.ok) return r;
  }
  return first;
};

const sourceLineToPdf = async (root: string, src: SourceLocation, column: number): Promise<SyncResult<PdfBox>> => {
  const { output } = await run(
    "synctex",
    ["view", "-i", `${src.line}:${column}:./${src.path}`, "-o", pdfPath(root), "-d", buildDir(root)],
    root,
  );
  const r = parseRecord(output);
  const [page, h, v, W, H] = ["Page", "h", "v", "W", "H"].map((k) => num(r, k));
  return page != null && h != null && v != null && W != null && H != null
    ? { ok: true, value: { page, x: h, y: v - H, width: W, height: H } }
    : { ok: false, error: "No PDF location found" };
};
