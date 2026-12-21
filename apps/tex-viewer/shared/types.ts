/** Types shared between server and client. */

export type FileNode =
  | { readonly kind: "file"; readonly name: string; readonly path: string }
  | { readonly kind: "dir"; readonly name: string; readonly path: string; readonly children: readonly FileNode[] };

export type CompileResult =
  | { readonly ok: true; readonly durationMs: number }
  | { readonly ok: false; readonly durationMs: number; readonly log: string };

export type SaveRequest = { readonly path: string; readonly content: string };
