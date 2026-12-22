import type { CompileResult, FileNode, FileOpResult, PdfBox, PdfLocation, SourceLocation, SyncResult, UiState, ExportResult, GitBase, SaveResult } from "../../shared/types.ts";

const expectOk = (r: Response): Response => {
  if (!r.ok) throw new Error(`${r.status} ${r.statusText}`);
  return r;
};

export const fetchTree = (): Promise<readonly FileNode[]> =>
  fetch("/api/tree").then(expectOk).then((r) => r.json() as Promise<readonly FileNode[]>);

export const fetchFile = (path: string): Promise<string> =>
  fetch(`/api/file?path=${encodeURIComponent(path)}`).then(expectOk).then((r) => r.text());

export const fetchGitBase = (path: string): Promise<GitBase> =>
  fetch(`/api/git-base?path=${encodeURIComponent(path)}`).then(expectOk).then((r) => r.json() as Promise<GitBase>);

export const saveFile = (path: string, content: string, base: string | null): Promise<SaveResult> =>
  fetch("/api/file", {
    method: "PUT",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ path, content, base }),
  }).then(expectOk).then((r) => r.json() as Promise<SaveResult>);

export const compile = (): Promise<CompileResult> =>
  fetch("/api/compile", { method: "POST" }).then(expectOk).then((r) => r.json() as Promise<CompileResult>);

export const pdfUrl = (version: number): string => `/api/pdf?v=${version}`;

const postJson = <T>(url: string, body: unknown): Promise<T> =>
  fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) })
    .then(expectOk)
    .then((r) => r.json() as Promise<T>);

export const renameFile = (from: string, to: string): Promise<FileOpResult> => postJson("/api/rename", { from, to });
export const newChapter = (name: string): Promise<FileOpResult> => postJson("/api/chapter", { name });

const getJson = <T>(url: string, params: Readonly<Record<string, string | number>>): Promise<T> =>
  fetch(`${url}?${new URLSearchParams(Object.entries(params).map(([k, v]) => [k, String(v)]))}`)
    .then(expectOk)
    .then((r) => r.json() as Promise<T>);

export const syncToSource = (loc: PdfLocation): Promise<SyncResult<SourceLocation>> =>
  getJson("/api/synctex/edit", loc);

export const syncToPdf = (src: SourceLocation, column: number, scan = false): Promise<SyncResult<PdfBox>> =>
  getJson("/api/synctex/view", { path: src.path, line: src.line, column, scan: scan ? 1 : 0 });

export const fetchUiState = (): Promise<UiState> => getJson("/api/ui-state", {});

export const saveUiState = (state: UiState): Promise<void> =>
  fetch("/api/ui-state", {
    method: "PUT",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(state),
  }).then(expectOk).then(() => undefined);

export const claimSession = (id: string): Promise<void> =>
  postJson<unknown>("/api/session/claim", { id }).catch(() => undefined).then(() => undefined);

export const exportPdf = (): Promise<ExportResult> => postJson("/api/export", {});
