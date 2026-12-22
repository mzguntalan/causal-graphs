import express, { type Request, type Response } from "express";
import { existsSync } from "node:fs";
import { copyFile, readFile, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import makeCompiler, { pdfPath } from "./compile.ts";
import { buildTree, safeResolve } from "./fsTree.ts";
import type { ExportResult, NewChapterRequest, RenameRequest, SaveRequest, SaveResult } from "../shared/types.ts";
import { newChapter, renameFile } from "./fileOps.ts";
import { pdfToSource, sourceToPdf } from "./synctex.ts";
import { headVersion } from "./git.ts";
import makeSessions from "./session.ts";
import { isUiState, loadUiState, saveUiState } from "./uiState.ts";

const APP_DIR = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const FILES_DIR = path.resolve(APP_DIR, "../../files");
const PORT = Number(process.env.PORT ?? 5173);
const HOST = "0.0.0.0";
const isProd = process.env.NODE_ENV === "production";

const compile = makeCompiler(FILES_DIR);
const sessions = makeSessions();
const UI_STATE_FILE = path.join(APP_DIR, ".ui-state.json");
const REPO_DIR = path.resolve(APP_DIR, "../..");
const EXPORT_PATH = path.join(REPO_DIR, "main.pdf");
const app = express();
app.use(express.json({ limit: "10mb" }));

const isSaveRequest = (b: unknown): b is SaveRequest =>
  typeof b === "object" && b !== null &&
  typeof (b as SaveRequest).path === "string" && typeof (b as SaveRequest).content === "string" &&
  ((b as SaveRequest).base === null || typeof (b as SaveRequest).base === "string");

const sendPdf = async (_req: Request, res: Response): Promise<void> => {
  if (!existsSync(pdfPath(FILES_DIR))) await compile();
  existsSync(pdfPath(FILES_DIR))
    ? res.set("Cache-Control", "no-store").sendFile(pdfPath(FILES_DIR))
    : res.status(500).send("Compilation failed");
};

app.get("/view", sendPdf);
app.get("/api/pdf", sendPdf);
app.get("/api/tree", async (_req, res) => { res.json(await buildTree(FILES_DIR)); });
app.get("/api/file", async (req, res) => {
  const abs = safeResolve(FILES_DIR, String(req.query.path ?? ""));
  abs ? res.type("text/plain").send(await readFile(abs, "utf8")) : res.status(400).send("bad path");
});
app.get("/api/git-base", async (req, res) => {
  const abs = safeResolve(FILES_DIR, String(req.query.path ?? ""));
  abs ? res.json(await headVersion(REPO_DIR, abs)) : res.status(400).send("bad path");
});
app.put("/api/file", async (req, res) => {
  const body: unknown = req.body;
  const abs = isSaveRequest(body) ? safeResolve(FILES_DIR, body.path) : null;
  if (!abs || !isSaveRequest(body)) { res.status(400).send("bad request"); return; }
  const reply = (result: SaveResult): void => { res.json(result); };
  const disk = await readFile(abs, "utf8").catch(() => null);
  if (body.base !== null && disk !== null && disk !== body.base) { reply({ kind: "conflict" }); return; }
  await writeFile(abs, body.content, "utf8");
  reply({ kind: "saved" });
});
const isRenameRequest = (b: unknown): b is RenameRequest =>
  typeof b === "object" && b !== null &&
  typeof (b as RenameRequest).from === "string" && typeof (b as RenameRequest).to === "string";
const isNewChapterRequest = (b: unknown): b is NewChapterRequest =>
  typeof b === "object" && b !== null && typeof (b as NewChapterRequest).name === "string";

app.post("/api/rename", async (req, res) => {
  const body: unknown = req.body;
  isRenameRequest(body) ? res.json(await renameFile(FILES_DIR, body.from, body.to)) : res.status(400).send("bad request");
});
app.post("/api/chapter", async (req, res) => {
  const body: unknown = req.body;
  isNewChapterRequest(body) ? res.json(await newChapter(FILES_DIR, body.name)) : res.status(400).send("bad request");
});
const numParam = (v: unknown): number | null => (typeof v === "string" && Number.isFinite(Number(v)) ? Number(v) : null);

app.get("/api/synctex/edit", async (req, res) => {
  const [page, x, y] = [req.query.page, req.query.x, req.query.y].map(numParam);
  page != null && x != null && y != null
    ? res.json(await pdfToSource(FILES_DIR, { page, x, y }))
    : res.status(400).send("bad request");
});
app.get("/api/synctex/view", async (req, res) => {
  const line = numParam(req.query.line);
  const column = numParam(req.query.column) ?? 0;
  const p = typeof req.query.path === "string" ? req.query.path : null;
  p && safeResolve(FILES_DIR, p) && line != null
    ? res.json(await sourceToPdf(FILES_DIR, { path: p, line }, column, req.query.scan === "1"))
    : res.status(400).send("bad request");
});
app.get("/api/session", sessions.connect);
app.post("/api/session/claim", (req, res) => {
  const id: unknown = (req.body as { id?: unknown }).id;
  typeof id === "string" ? (sessions.claim(id), res.sendStatus(204)) : res.status(400).send("bad request");
});
app.get("/api/ui-state", async (_req, res) => { res.json(await loadUiState(UI_STATE_FILE)); });
app.put("/api/ui-state", async (req, res) => {
  const body: unknown = req.body;
  isUiState(body) ? (await saveUiState(UI_STATE_FILE, body), res.sendStatus(204)) : res.status(400).send("bad request");
});
app.post("/api/compile", async (_req, res) => { res.json(await compile()); });

/** Copy the latest compiled PDF (files/build/main.pdf) to <repo>/main.pdf, replacing it. */
app.post("/api/export", async (_req, res) => {
  const result: ExportResult = existsSync(pdfPath(FILES_DIR))
    ? await copyFile(pdfPath(FILES_DIR), EXPORT_PATH).then(
        (): ExportResult => ({ ok: true, path: path.relative(REPO_DIR, EXPORT_PATH) }),
        (e: unknown): ExportResult => ({ ok: false, error: String(e) }))
    : { ok: false, error: "No compiled PDF yet: compile first." };
  res.json(result);
});
app.get("/", (_req, res) => res.redirect("/edit"));

if (isProd) {
  const dist = path.join(APP_DIR, "dist");
  app.use(express.static(dist));
  app.get("/edit", (_req, res) => res.sendFile(path.join(dist, "index.html")));
} else {
  const { createServer } = await import("vite");
  const vite = await createServer({ root: APP_DIR, server: { middlewareMode: true, allowedHosts: true }, appType: "custom" });
  app.use(vite.middlewares);
  app.get("/edit", async (req, res) => {
    const html = await readFile(path.join(APP_DIR, "index.html"), "utf8");
    res.type("html").send(await vite.transformIndexHtml(req.originalUrl, html));
  });
}

app.listen(PORT, HOST, () => console.log(`tex-viewer on http://${HOST}:${PORT}  (/view, /edit)`));
