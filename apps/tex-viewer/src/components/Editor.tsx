import { acceptCompletion, autocompletion } from "@codemirror/autocomplete";
import { indentWithTab } from "@codemirror/commands";
import { StreamLanguage } from "@codemirror/language";
import { stex } from "@codemirror/legacy-modes/mode/stex";
import { EditorState, Prec } from "@codemirror/state";
import { EditorView, keymap } from "@codemirror/view";
import { basicSetup } from "codemirror";
import { forwardRef, useEffect, useImperativeHandle, useRef } from "react";
import { texCompletions } from "../lib/texCompletions.ts";

export type ViewState = { readonly cursor: number; readonly scrollTop: number };

export type Placement =
  | { readonly kind: "line"; readonly line: number }
  | { readonly kind: "view"; readonly view: ViewState };

export type EditorHandle = {
  readonly jumpToLine: (line: number) => void;
  readonly viewState: () => ViewState | null;
};

type Props = {
  readonly docKey: string; // remount state when the open file changes
  readonly initial: string;
  readonly onChange: (text: string) => void;
  readonly onSave: (text: string) => void;
  readonly initialPlacement?: Placement;
  /** Double-click at (1-based line, 0-based column). Default word selection is kept. */
  readonly onDoubleClick: (line: number, column: number) => void;
};

const jumpTo = (v: EditorView, line: number): void => {
  const l = v.state.doc.line(Math.max(1, Math.min(line, v.state.doc.lines)));
  v.dispatch({ selection: { anchor: l.from, head: l.to }, effects: EditorView.scrollIntoView(l.from, { y: "center" }) });
  v.focus();
};

const restoreView = (v: EditorView, { cursor, scrollTop }: ViewState): void => {
  v.dispatch({ selection: { anchor: Math.min(cursor, v.state.doc.length) } });
  requestAnimationFrame(() => { v.scrollDOM.scrollTop = scrollTop; });
  v.focus();
};

const applyPlacement = (v: EditorView, placement: Placement): void => {
  switch (placement.kind) {
    case "line": return jumpTo(v, placement.line);
    case "view": return restoreView(v, placement.view);
  }
};

const Editor = forwardRef<EditorHandle, Props>(({ docKey, initial, onChange, onSave, initialPlacement, onDoubleClick }, ref) => {
  const host = useRef<HTMLDivElement>(null);
  const view = useRef<EditorView | null>(null);
  const callbacks = useRef({ onChange, onSave, onDoubleClick });
  callbacks.current = { onChange, onSave, onDoubleClick };

  useEffect(() => {
    if (!host.current) return;
    const v = new EditorView({
      parent: host.current,
      state: EditorState.create({
        doc: initial,
        extensions: [
          // Tab: accept completion if open, else indent (never moves focus).
          Prec.highest(keymap.of([{ key: "Tab", run: acceptCompletion }])),
          keymap.of([indentWithTab]),
          keymap.of([{ key: "Mod-s", preventDefault: true, run: (ed) => (callbacks.current.onSave(ed.state.doc.toString()), true) }]),
          basicSetup,
          StreamLanguage.define(stex),
          autocompletion({ override: [texCompletions] }),
          EditorView.lineWrapping,
          EditorView.domEventHandlers({
            dblclick: (e, ed) => {
              const pos = ed.posAtCoords({ x: e.clientX, y: e.clientY });
              if (pos == null) return false;
              const line = ed.state.doc.lineAt(pos);
              callbacks.current.onDoubleClick(line.number, pos - line.from);
              return false;
            },
          }),
          EditorView.updateListener.of((u) => u.docChanged && callbacks.current.onChange(u.state.doc.toString())),
        ],
      }),
    });
    view.current = v;
    if (initialPlacement) applyPlacement(v, initialPlacement);
    return () => v.destroy();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [docKey]);

  useImperativeHandle(ref, () => ({
    jumpToLine: (line) => view.current && jumpTo(view.current, line),
    viewState: () => view.current
      ? { cursor: view.current.state.selection.main.head, scrollTop: view.current.scrollDOM.scrollTop }
      : null,
  }));

  return <div className="editor" ref={host} />;
});

export default Editor;
