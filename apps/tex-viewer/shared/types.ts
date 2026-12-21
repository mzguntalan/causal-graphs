/** Types shared between server and client. */

export type FileNode =
  | { readonly kind: "file"; readonly name: string; readonly path: string }
  | { readonly kind: "dir"; readonly name: string; readonly path: string; readonly children: readonly FileNode[] };

export type CompileResult =
  | { readonly ok: true; readonly durationMs: number }
  | { readonly ok: false; readonly durationMs: number; readonly log: string };

export type SaveRequest = { readonly path: string; readonly content: string };

export type RenameRequest = { readonly from: string; readonly to: string };
export type NewChapterRequest = { readonly name: string };

/** Result of a structural file operation; `path` is the resulting file. */
export type FileOpResult =
  | { readonly ok: true; readonly path: string; readonly updatedFiles: readonly string[] }
  | { readonly ok: false; readonly error: string };
