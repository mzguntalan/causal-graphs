import type { OutlineEntry } from "../lib/outline.ts";

type Props = { readonly entries: readonly OutlineEntry[]; readonly onJump: (line: number) => void };

const Outline = ({ entries, onJump }: Props) => (
  <div className="panel">
    <div className="panel-title">Structure</div>
    <div className="panel-body">
      {entries.length === 0 && <div className="muted">No sections</div>}
      {entries.map((e) => (
        <div key={e.line} className="tree-item" style={{ paddingLeft: `${0.5 + e.depth * 0.7}rem` }} onClick={() => onJump(e.line)}>
          {e.title}
        </div>
      ))}
    </div>
  </div>
);

export default Outline;
