/** Types shared between server and client. */

export type FileNode =
  | { readonly kind: "file"; readonly name: string; readonly path: string }
  | { readonly kind: "dir"; readonly name: string; readonly path: string; readonly children: readonly FileNode[] };

export type CompileResult =
  | { readonly ok: true; readonly durationMs: number }
  | { readonly ok: false; readonly durationMs: number; readonly log: string };

/** `base` is the content the edit started from; `null` overwrites whatever is on disk. */
export type SaveRequest = { readonly path: string; readonly content: string; readonly base: string | null };

export type SaveResult = { readonly kind: "saved" } | { readonly kind: "conflict" };

export type RenameRequest = { readonly from: string; readonly to: string };
export type NewChapterRequest = { readonly name: string };

/** Result of a structural file operation; `path` is the resulting file. */
export type FileOpResult =
  | { readonly ok: true; readonly path: string; readonly updatedFiles: readonly string[] }
  | { readonly ok: false; readonly error: string };

/** A PDF location: 1-based page, coordinates in PDF points from the page's top-left. */
export type PdfLocation = { readonly page: number; readonly x: number; readonly y: number };
/** A box on a PDF page (PDF points, top-left origin). */
export type PdfBox = PdfLocation & { readonly width: number; readonly height: number };
/** A source location: path relative to files/, 1-based line. */
export type SourceLocation = { readonly path: string; readonly line: number };

export type SyncResult<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: string };

/** Only one browser tab edits at a time. */
export type SessionStatus = "active" | "inactive";
export type SessionEvent = { readonly status: SessionStatus };

/** UI state persisted on the server, so it survives reloads and devices. */
export type UiState = { readonly lastFile: string | null };

/** Result of copying the compiled PDF to the repository root. */
export type ExportResult =
  | { readonly ok: true; readonly path: string }
  | { readonly ok: false; readonly error: string };

/** The committed (HEAD) version of a file, for change marks in the editor. */
export type GitBase =
  | { readonly kind: "tracked"; readonly content: string }
  | { readonly kind: "untracked" };
