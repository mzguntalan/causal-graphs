import { acceptCompletion, autocompletion } from "@codemirror/autocomplete";
import { indentWithTab } from "@codemirror/commands";
import { StreamLanguage } from "@codemirror/language";
import { stex } from "@codemirror/legacy-modes/mode/stex";
import { EditorState, Prec } from "@codemirror/state";
import { EditorView, keymap } from "@codemirror/view";
import { basicSetup } from "codemirror";
import { forwardRef, useEffect, useImperativeHandle, useRef } from "react";
import { texCompletions } from "../lib/texCompletions.ts";

export type EditorHandle = { readonly jumpToLine: (line: number) => void };

type Props = {
  readonly docKey: string; // remount state when the open file changes
  readonly initial: string;
  readonly onChange: (text: string) => void;
  readonly onSave: (text: string) => void;
};

const Editor = forwardRef<EditorHandle, Props>(({ docKey, initial, onChange, onSave }, ref) => {
  const host = useRef<HTMLDivElement>(null);
  const view = useRef<EditorView | null>(null);
  const callbacks = useRef({ onChange, onSave });
  callbacks.current = { onChange, onSave };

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
          EditorView.updateListener.of((u) => u.docChanged && callbacks.current.onChange(u.state.doc.toString())),
        ],
      }),
    });
    view.current = v;
    return () => v.destroy();
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [docKey]);

  useImperativeHandle(ref, () => ({
    jumpToLine: (line) => {
      const v = view.current;
      if (!v) return;
      const pos = v.state.doc.line(Math.min(line, v.state.doc.lines)).from;
      v.dispatch({ selection: { anchor: pos }, effects: EditorView.scrollIntoView(pos, { y: "start" }) });
      v.focus();
    },
  }));

  return <div className="editor" ref={host} />;
});

export default Editor;
