import { acceptCompletion, autocompletion } from "@codemirror/autocomplete";
import { indentWithTab } from "@codemirror/commands";
import { StreamLanguage } from "@codemirror/language";
import { stex } from "@codemirror/legacy-modes/mode/stex";
import { EditorState, Prec, RangeSet, StateEffect, StateField } from "@codemirror/state";
import { EditorView, GutterMarker, gutter, keymap } from "@codemirror/view";
import { lineMarks, type LineMark, type LineMarks } from "../lib/lineDiff.ts";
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
  /** Committed text to mark changes against; `null` shows no marks. */
  readonly baseText: string | null;
  /** Double-click at (1-based line, 0-based column). Default word selection is kept. */
  readonly onDoubleClick: (line: number, column: number) => void;
};

class ChangeMarker extends GutterMarker {
  constructor(readonly mark: LineMark) { super(); }
  override eq(other: ChangeMarker): boolean { return other.mark === this.mark; }
  override toDOM(): HTMLElement {
    const el = document.createElement("div");
    el.className = `change-mark change-mark-${this.mark}`;
    return el;
  }
}

const markers: Readonly<Record<LineMark, ChangeMarker>> = {
  added: new ChangeMarker("added"),
  modified: new ChangeMarker("modified"),
  deleted: new ChangeMarker("deleted"),
};

const setMarks = StateEffect.define<LineMarks>();

const marksField = StateField.define<RangeSet<GutterMarker>>({
  create: () => RangeSet.empty,
  update: (value, tr) => {
    const effect = tr.effects.find((e) => e.is(setMarks));
    if (!effect) return value.map(tr.changes);
    const doc = tr.state.doc;
    const ranges = [...(effect.value as LineMarks)]
      .filter(([line]) => line >= 1 && line <= doc.lines)
      .sort(([a], [b]) => a - b)
      .map(([line, mark]) => markers[mark].range(doc.line(line).from));
    return RangeSet.of(ranges);
  },
});

const changeGutter = [
  marksField,
  gutter({ class: "cm-change-gutter", markers: (v) => v.state.field(marksField) }),
];

const MARKS_DELAY_MS = 250;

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

const Editor = forwardRef<EditorHandle, Props>(({ docKey, initial, onChange, onSave, initialPlacement, onDoubleClick, baseText }, ref) => {
  const host = useRef<HTMLDivElement>(null);
  const view = useRef<EditorView | null>(null);
  const callbacks = useRef({ onChange, onSave, onDoubleClick });
  callbacks.current = { onChange, onSave, onDoubleClick };
  const base = useRef(baseText);
  const marksTimer = useRef<number | undefined>(undefined);

  const refreshMarks = (v: EditorView): void => {
    window.clearTimeout(marksTimer.current);
    marksTimer.current = window.setTimeout(() => {
      const marks = base.current === null ? new Map() : lineMarks(base.current, v.state.doc.toString());
      v.dispatch({ effects: setMarks.of(marks) });
    }, MARKS_DELAY_MS);
  };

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
          changeGutter,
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
          EditorView.updateListener.of((u) => {
            if (!u.docChanged) return;
            callbacks.current.onChange(u.state.doc.toString());
            refreshMarks(u.view);
          }),
        ],
      }),
    });
    view.current = v;
    if (initialPlacement) applyPlacement(v, initialPlacement);
    return () => { window.clearTimeout(marksTimer.current); v.destroy(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [docKey]);

  useEffect(() => {
    base.current = baseText;
    if (view.current) refreshMarks(view.current);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [baseText, docKey]);

  useImperativeHandle(ref, () => ({
    jumpToLine: (line) => view.current && jumpTo(view.current, line),
    viewState: () => view.current
      ? { cursor: view.current.state.selection.main.head, scrollTop: view.current.scrollDOM.scrollTop }
      : null,
  }));

  return <div className="editor" ref={host} />;
});

export default Editor;
