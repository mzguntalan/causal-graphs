import { useState } from "react";
import type { FileNode } from "../../shared/types.ts";
import InlineInput from "./InlineInput.tsx";

type Props = {
  readonly nodes: readonly FileNode[];
  readonly activePath: string | null;
  readonly onOpen: (path: string) => void;
  readonly onRename: (from: string, to: string) => void;
  readonly onNewChapter: (name: string) => void;
};

type NodeProps = Pick<Props, "activePath" | "onOpen" | "onRename"> & {
  readonly node: FileNode;
  readonly depth: number;
  readonly renaming: string | null;
  readonly setRenaming: (path: string | null) => void;
};

const siblingPath = (path: string, name: string): string =>
  path.includes("/") ? `${path.slice(0, path.lastIndexOf("/"))}/${name}` : name;

const Node = (props: NodeProps) => {
  const { node, depth, activePath, onOpen, onRename, renaming, setRenaming } = props;
  const [open, setOpen] = useState(true);
  const style = { paddingLeft: `${0.5 + depth * 0.9}rem` };
  switch (node.kind) {
    case "file":
      return renaming === node.path ? (
        <div className="tree-item" style={style}>
          <InlineInput
            initial={node.name}
            onCancel={() => setRenaming(null)}
            onCommit={(name) => { setRenaming(null); name !== node.name && onRename(node.path, siblingPath(node.path, name)); }}
          />
        </div>
      ) : (
        <div
          className={`tree-item ${node.path === activePath ? "active" : ""}`}
          style={style}
          title="Double-click to rename"
          onClick={() => onOpen(node.path)}
          onDoubleClick={() => setRenaming(node.path)}
        >
          {node.name}
        </div>
      );
    case "dir":
      return (
        <>
          <div className="tree-item tree-dir" style={style} onClick={() => setOpen(!open)}>
            {open ? "▾" : "▸"} {node.name}
          </div>
          {open && node.children.map((c) => <Node {...props} key={c.path} node={c} depth={depth + 1} />)}
        </>
      );
  }
};

const FileTree = ({ nodes, activePath, onOpen, onRename, onNewChapter }: Props) => {
  const [renaming, setRenaming] = useState<string | null>(null);
  const [creating, setCreating] = useState(false);
  return (
    <div className="panel">
      <div className="panel-title">Files</div>
      <div className="panel-body">
        {nodes.map((n) => (
          <Node key={n.path} node={n} depth={0} activePath={activePath} onOpen={onOpen} onRename={onRename} renaming={renaming} setRenaming={setRenaming} />
        ))}
        {creating && (
          <div className="tree-item">
            <InlineInput
              initial=""
              placeholder="Chapter title"
              onCancel={() => setCreating(false)}
              onCommit={(name) => { setCreating(false); onNewChapter(name); }}
            />
          </div>
        )}
      </div>
      <div className="panel-actions">
        <button onClick={() => setCreating(true)}>+ Chapter</button>
      </div>
    </div>
  );
};

export default FileTree;
