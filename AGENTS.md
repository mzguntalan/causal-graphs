# CLAUDE.md

## Purpose

A LaTeX book on causal graphs, written by the user to learn, study and think. Plus helper apps.

User writes narratives, direction, definitions, prose, proofs, and ideas. CLAUDE helps on figures,
layout, refactoring, and LEAN verification.

## Layout

- `files/` — the book. Entry point `files/main.tex`; build output goes to `files/build/` (gitignored).
- `apps/tex-viewer/` — React + Vite client, Express server (run with `tsx`), one process.
  - `npm run dev` → http://0.0.0.0:5173 (`PORT` env overrides). `npm run build && npm start` for prod.
  - `/view` serves the compiled `main.pdf`; `/edit` is the editor.
  - `server/` — API: `GET /api/tree`, `GET|PUT /api/file`, `POST /api/compile`, `GET /api/pdf`.
    Compile = `pdflatex`, `biber`, `pdflatex` in `files/` (no latexmk installed), serialized.
    Bibliography: one `.bib` per chapter (`files/chapters/c1_bib.bib`), listed in `main.tex`.
  - `shared/types.ts` — types shared by server and client (`FileNode`, `CompileResult`, ...).
  - `src/components/` — MenuBar, FileTree, Outline, Editor (CodeMirror 6 + stex mode), PdfViewer (pdfjs-dist), Toast, StatusBar.
  - `src/lib/` — pure logic: `api.ts`, `outline.ts` (section structure), `texCompletions.ts`.
  - Check with `npx tsc --noEmit`.
- `apps/interactive-gallery/` — React + Vite, client only: simulates the BCGs of the book's examples.
  - `npm run dev` → http://0.0.0.0:5174. `/` is the Example Gallery, `/example/<slug>` a simulation.
  - `src/lib/` — `bcg.ts` (types, definition check), `simulate.ts` (propagation, forcing), `geometry.ts` (TikZ-like curves).
  - `src/examples/` — one file per example: the graph and its drawing, in TikZ coordinates.
  - Check with `npx tsc --noEmit` and `npm test`.

## Coding style (user preference)

- Functional programming: pure functions, immutable data (`readonly`), no classes.
- Type annotations everywhere; strict TS. Enforce structure via types — discriminated unions
  (e.g. `Zoom`, `FileNode`, `CompileResult`) with exhaustive `switch`, not loose flags.
- Clean code: small modules, pure logic in `lib/`, UI in `components/`.
- Avoid line comments and prefer clear functions and variable names, unless it helps with readability
- Ask on adding dependencies

## Lean (`lean/`)

- Lake project `CausalGraphs` with Mathlib. Toolchain via elan (`~/.elan/bin`). Build: `cd lean && lake build`.
- **The TeX is the source of truth** for definitions and statements; Lean must say the same thing.
  The user directs what and how to prove; Claude writes the Lean.
- One module per chapter topic: `lean/CausalGraphs/Chapter1/*.lean`; each file's docstring names its TeX label.
- Every definition/theorem in the TeX gets a comment on the line above:
  `% lean: <Fully.Qualified.Name>   (<path>)` or `% lean: TODO`.
- `lean/check.sh` builds, then verifies each `% lean:` reference exists and is sorry-free.
- Probability: use finite sums over signatures (`F → Bool`), not Mathlib measure theory.
