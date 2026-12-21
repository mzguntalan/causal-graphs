import { readdir } from "node:fs/promises";
import path from "node:path";
import type { FileNode } from "../shared/types.ts";

const IGNORED: ReadonlySet<string> = new Set(["build", ".git"]);

export const buildTree = async (root: string, rel = ""): Promise<readonly FileNode[]> => {
  const entries = await readdir(path.join(root, rel), { withFileTypes: true });
  const nodes = await Promise.all(
    entries
      .filter((e) => !IGNORED.has(e.name) && !e.name.startsWith("."))
      .map(async (e): Promise<FileNode> => {
        const p = path.posix.join(rel, e.name);
        return e.isDirectory()
          ? { kind: "dir", name: e.name, path: p, children: await buildTree(root, p) }
          : { kind: "file", name: e.name, path: p };
      }),
  );
  return [...nodes].sort((a, b) => (a.kind === b.kind ? a.name.localeCompare(b.name) : a.kind === "dir" ? -1 : 1));
};

/** Resolve a client-supplied path inside root, rejecting traversal. */
export const safeResolve = (root: string, rel: string): string | null => {
  const abs = path.resolve(root, rel);
  return abs.startsWith(path.resolve(root) + path.sep) ? abs : null;
};
