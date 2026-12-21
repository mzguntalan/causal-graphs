import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import type { FileNode } from "../shared/types.ts";
import Editor, { type EditorHandle } from "./components/Editor.tsx";
import FileTree from "./components/FileTree.tsx";
import MenuBar from "./components/MenuBar.tsx";
import Outline from "./components/Outline.tsx";
import PdfViewer from "./components/PdfViewer.tsx";
import StatusBar from "./components/StatusBar.tsx";
import Toast, { type ToastMessage } from "./components/Toast.tsx";
import * as api from "./lib/api.ts";
import { outline } from "./lib/outline.ts";

type OpenFile = { readonly path: string; readonly initial: string; readonly loadedAt: number };

const DEFAULT_FILE = "main.tex";
const TOAST_MS = 2500;

const useToast = () => {
  const [toast, setToast] = useState<ToastMessage | null>(null);
  const show = useCallback((kind: ToastMessage["kind"], text: string, sticky = false) => {
    const id = Date.now();
    setToast({ id, kind, text });
    if (!sticky) setTimeout(() => setToast((t) => (t?.id === id ? null : t)), TOAST_MS);
  }, []);
  return [toast, show] as const;
};

const App = () => {
  const [tree, setTree] = useState<readonly FileNode[]>([]);
  const [file, setFile] = useState<OpenFile | null>(null);
  const [text, setText] = useState("");
  const [compiling, setCompiling] = useState(false);
  const [pdfVersion, setPdfVersion] = useState(Date.now());
  const [toast, showToast] = useToast();
  const editor = useRef<EditorHandle>(null);

  const refreshTree = useCallback(() => api.fetchTree().then(setTree), []);

  const openFile = useCallback(async (path: string) => {
    const content = await api.fetchFile(path);
    setFile({ path, initial: content, loadedAt: Date.now() });
    setText(content);
  }, []);

  useEffect(() => {
    void refreshTree();
    void openFile(DEFAULT_FILE);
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
    await api.saveFile(file.path, content);
    await runCompile();
  }, [file, runCompile]);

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

  const entries = useMemo(() => outline(text), [text]);

  return (
    <div className="app">
      <MenuBar onCompile={() => void runCompile()} compiling={compiling} />
      <main className="panes">
        <aside className="pane pane-left">
          <FileTree nodes={tree} activePath={file?.path ?? null} onOpen={(p) => void openFile(p)}
            onRename={(f, t) => void rename(f, t)} onNewChapter={(n) => void addChapter(n)} />
          <Outline entries={entries} onJump={(l) => editor.current?.jumpToLine(l)} />
        </aside>
        <section className="pane pane-middle">
          {file && <Editor ref={editor} docKey={`${file.path}@${file.loadedAt}`} initial={file.initial} onChange={setText} onSave={(c) => void save(c)} />}
          <Toast toast={toast} />
        </section>
        <section className="pane pane-right">
          <PdfViewer url={api.pdfUrl(pdfVersion)} />
        </section>
      </main>
      <StatusBar />
    </div>
  );
};

export default App;
