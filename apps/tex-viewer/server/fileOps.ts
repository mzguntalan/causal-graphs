import { access, mkdir, readFile, rename, writeFile } from "node:fs/promises";
import path from "node:path";
import type { FileNode, FileOpResult } from "../shared/types.ts";
import { buildTree, safeResolve } from "./fsTree.ts";
import { appendInput, chapterTemplate, rewriteRefs, slugify } from "./texRefs.ts";

const exists = (p: string): Promise<boolean> => access(p).then(() => true, () => false);

const texFiles = (nodes: readonly FileNode[]): readonly string[] =>
  nodes.flatMap((n) => (n.kind === "dir" ? texFiles(n.children) : n.name.endsWith(".tex") ? [n.path] : []));

/** Rename a file and rewrite references to it in every .tex file. */
export const renameFile = async (root: string, from: string, to: string): Promise<FileOpResult> => {
  const src = safeResolve(root, from);
  const dst = safeResolve(root, to);
  if (!src || !dst) return { ok: false, error: "Invalid path" };
  if (!(await exists(src))) return { ok: false, error: `${from} does not exist` };
  if (await exists(dst)) return { ok: false, error: `${to} already exists` };
  await mkdir(path.dirname(dst), { recursive: true });
  await rename(src, dst);
  const updated = await Promise.all(
    texFiles(await buildTree(root)).map(async (rel) => {
      const abs = path.join(root, rel);
      const before = await readFile(abs, "utf8");
      const after = rewriteRefs(before, from, to);
      return after === before ? [] : (await writeFile(abs, after, "utf8"), [rel]);
    }),
  );
  return { ok: true, path: to, updatedFiles: updated.flat() };
};

/** Create chapters/<slug>.tex and register it in main.tex. */
export const newChapter = async (root: string, title: string): Promise<FileOpResult> => {
  const slug = slugify(title);
  if (!slug) return { ok: false, error: "Empty name" };
  const rel = `chapters/${slug}.tex`;
  const abs = path.join(root, rel);
  if (await exists(abs)) return { ok: false, error: `${rel} already exists` };
  await mkdir(path.dirname(abs), { recursive: true });
  await writeFile(abs, chapterTemplate(title.trim().replace(/\.tex$/, "")), "utf8");
  const mainPath = path.join(root, "main.tex");
  await writeFile(mainPath, appendInput(await readFile(mainPath, "utf8"), rel), "utf8");
  return { ok: true, path: rel, updatedFiles: ["main.tex"] };
};
