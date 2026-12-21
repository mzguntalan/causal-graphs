import type { CompileResult, FileNode } from "../../shared/types.ts";

const expectOk = (r: Response): Response => {
  if (!r.ok) throw new Error(`${r.status} ${r.statusText}`);
  return r;
};

export const fetchTree = (): Promise<readonly FileNode[]> =>
  fetch("/api/tree").then(expectOk).then((r) => r.json() as Promise<readonly FileNode[]>);

export const fetchFile = (path: string): Promise<string> =>
  fetch(`/api/file?path=${encodeURIComponent(path)}`).then(expectOk).then((r) => r.text());

export const saveFile = (path: string, content: string): Promise<void> =>
  fetch("/api/file", {
    method: "PUT",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ path, content }),
  }).then(expectOk).then(() => undefined);

export const compile = (): Promise<CompileResult> =>
  fetch("/api/compile", { method: "POST" }).then(expectOk).then((r) => r.json() as Promise<CompileResult>);

export const pdfUrl = (version: number): string => `/api/pdf?v=${version}`;
