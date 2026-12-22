import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import type { FileNode, PdfLocation } from "../shared/types.ts";
import Editor, { type EditorHandle, type Placement } from "./components/Editor.tsx";
import FileTree from "./components/FileTree.tsx";
import MenuBar from "./components/MenuBar.tsx";
import Outline from "./components/Outline.tsx";
import PdfViewer, { type PdfHighlight } from "./components/PdfViewer.tsx";
import StatusBar from "./components/StatusBar.tsx";
import Toast, { type ToastMessage } from "./components/Toast.tsx";
import * as api from "./lib/api.ts";
import { outline } from "./lib/outline.ts";
import { useChangedOnDisk } from "./lib/useChangedOnDisk.ts";

type OpenFile = { readonly path: string; readonly initial: string; readonly loadedAt: number; readonly placement?: Placement };

const DEFAULT_FILE = "main.tex";
const TOAST_MS = 2500;
const CONFIRM_MS = 6000;

const useToast = () => {
  const [toast, setToast] = useState<ToastMessage | null>(null);
  const show = useCallback((kind: ToastMessage["kind"], text: string, sticky = false) => {
    const id = Date.now();
    setToast({ id, kind, text });
    if (!sticky) setTimeout(() => setToast((t) => (t?.id === id ? null : t)), TOAST_MS);
  }, []);
  return [toast, show] as const;
};

type Confirmable = "overwrite" | "discard";

/** A destructive action runs only when it is asked for twice within `CONFIRM_MS`. */
const useConfirmTwice = () => {
  const armed = useRef<{ readonly action: Confirmable; readonly at: number } | null>(null);
  return useCallback((action: Confirmable): boolean => {
    const confirmed = armed.current?.action === action && Date.now() - armed.current.at < CONFIRM_MS;
    armed.current = confirmed ? null : { action, at: Date.now() };
    return confirmed;
  }, []);
};

const App = () => {
  const [tree, setTree] = useState<readonly FileNode[]>([]);
  const [file, setFile] = useState<OpenFile | null>(null);
  const [text, setText] = useState("");
  const [compiling, setCompiling] = useState(false);
  const [pdfVersion, setPdfVersion] = useState(Date.now());
  const [toast, showToast] = useToast();
  const editor = useRef<EditorHandle>(null);
  const [gitBase, setGitBase] = useState<string | null>(null);
  const [highlight, setHighlight] = useState<PdfHighlight | null>(null);
  const changedOnDisk = useChangedOnDisk(file?.path ?? null, file?.initial ?? "");
  const confirmTwice = useConfirmTwice();

  const refreshTree = useCallback(() => api.fetchTree().then(setTree), []);

  const loadGitBase = useCallback(async (path: string) => {
    const base = await api.fetchGitBase(path).catch(() => null);
    setGitBase(base === null ? null : base.kind === "tracked" ? base.content : "");
  }, []);

  const openFile = useCallback(async (path: string, placement?: Placement) => {
    const content = await api.fetchFile(path);
    setFile({ path, initial: content, loadedAt: Date.now(), placement });
    setText(content);
    void loadGitBase(path);
    void api.saveUiState({ lastFile: path });
  }, [loadGitBase]);

  /** Restore the last open file and scroll the viewer to its beginning. */
  useEffect(() => {
    void refreshTree();
    const restore = async () => {
      const { lastFile } = await api.fetchUiState().catch(() => ({ lastFile: null }));
      const tryOpen = (p: string): Promise<boolean> => openFile(p).then(() => true, () => false);
      const path = lastFile && (await tryOpen(lastFile)) ? lastFile : DEFAULT_FILE;
      if (path === DEFAULT_FILE) await openFile(DEFAULT_FILE);
      const r = await api.syncToPdf({ path, line: 1 }, 0, true);
      if (r.ok) setHighlight({ ...r.value, nonce: Date.now(), flash: false });
    };
    void restore();
  }, [openFile, refreshTree]);

  const runCompile = useCallback(async () => {
    setCompiling(true);
    showToast("info", "Compiling…", true);
    try {
      const result = await api.compile();
      result.ok
        ? showToast("success", `Compiled in ${(result.durationMs / 1000).toFixed(1)}s`)
        : (console.error(result.log), showToast("error", "Compile failed — see console for log"));
      if (result.ok) setPdfVersion(Date.now());
    } catch (e) {
      showToast("error", `Compile error: ${String(e)}`);
    } finally {
      setCompiling(false);
    }
  }, [showToast]);

  const save = useCallback(async (content: string) => {
    if (!file) return;
    const result = await api.saveFile(file.path, content, file.initial);
    if (result.kind === "conflict") {
      if (!confirmTwice("overwrite")) return showToast("error", "Not saved: file changed on disk. Save again to overwrite it");
      await api.saveFile(file.path, content, null);
    }
    setFile((f) => (f && f.path === file.path ? { ...f, initial: content } : f));
    await runCompile();
  }, [file, confirmTwice, runCompile, showToast]);

  const rename = useCallback(async (from: string, to: string) => {
    const r = await api.renameFile(from, to);
    if (!r.ok) { showToast("error", r.error); return; }
    await refreshTree();
    if (file?.path === from) await openFile(r.path);
    const others = r.updatedFiles.filter((f) => f !== r.path);
    showToast("success", others.length ? `Renamed; updated ${others.join(", ")}` : "Renamed");
    if (file && others.includes(file.path)) await openFile(file.path);
    if (others.length) await runCompile();
  }, [file, openFile, refreshTree, runCompile, showToast]);

  const addChapter = useCallback(async (name: string) => {
    const r = await api.newChapter(name);
    if (!r.ok) { showToast("error", r.error); return; }
    await refreshTree();
    await openFile(r.path);
    await runCompile();
  }, [openFile, refreshTree, runCompile, showToast]);

  const exportPdf = useCallback(async () => {
    const r = await api.exportPdf().catch((e: unknown) => ({ ok: false as const, error: String(e) }));
    r.ok ? showToast("success", `Exported to ${r.path}`) : showToast("error", `Export failed: ${r.error}`);
  }, [showToast]);

  const pdfToSource = useCallback(async (loc: PdfLocation) => {
    const r = await api.syncToSource(loc);
    if (!r.ok) { showToast("error", r.error); return; }
    r.value.path === file?.path ? editor.current?.jumpToLine(r.value.line) : await openFile(r.value.path, { kind: "line", line: r.value.line });
  }, [file, openFile, showToast]);

  const sourceToPdf = useCallback(async (line: number, column: number) => {
    if (!file) return;
    const r = await api.syncToPdf({ path: file.path, line }, column);
    r.ok ? setHighlight({ ...r.value, nonce: Date.now(), flash: true }) : showToast("error", r.error);
  }, [file, showToast]);

  const refresh = useCallback(async () => {
    await refreshTree();
    setPdfVersion(Date.now());
    if (!file) return;
    if (text !== file.initial && !confirmTwice("discard"))
      return showToast("error", "You have unsaved changes. Refresh again to discard them");
    const view = editor.current?.viewState();
    await openFile(file.path, view ? { kind: "view", view } : undefined).catch(() => showToast("error", `${file.path} no longer exists`));
    showToast("success", "Refreshed");
  }, [file, text, confirmTwice, openFile, refreshTree, showToast]);

  const entries = useMemo(() => outline(text), [text]);

  return (
    <div className="app">
      <MenuBar onCompile={() => void runCompile()} compiling={compiling} onRefresh={() => void refresh()} changedOnDisk={changedOnDisk} />
      <main className="panes">
        <aside className="pane pane-left">
          <FileTree nodes={tree} activePath={file?.path ?? null} onOpen={(p) => void openFile(p)}
            onRename={(f, t) => void rename(f, t)} onNewChapter={(n) => void addChapter(n)} />
          <Outline entries={entries} onJump={(l) => editor.current?.jumpToLine(l)} />
        </aside>
        <section className="pane pane-middle">
          {file && <Editor ref={editor} docKey={`${file.path}@${file.loadedAt}`} initial={file.initial} onChange={setText} onSave={(c) => void save(c)}
              initialPlacement={file.placement} baseText={gitBase} onDoubleClick={(l, c) => void sourceToPdf(l, c)} />}
          <Toast toast={toast} />
        </section>
        <section className="pane pane-right">
          <PdfViewer url={api.pdfUrl(pdfVersion)} highlight={highlight} onDoubleClick={(l) => void pdfToSource(l)}
                     onExport={() => void exportPdf()} />
        </section>
      </main>
      <StatusBar />
    </div>
  );
};

export default App;
