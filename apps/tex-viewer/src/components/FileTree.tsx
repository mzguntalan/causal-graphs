import { useState } from "react";
import type { FileNode } from "../../shared/types.ts";

type Props = {
  readonly nodes: readonly FileNode[];
  readonly activePath: string | null;
  readonly onOpen: (path: string) => void;
};

const Node = ({ node, depth, activePath, onOpen }: { readonly node: FileNode; readonly depth: number } & Omit<Props, "nodes">) => {
  const [open, setOpen] = useState(true);
  const style = { paddingLeft: `${0.5 + depth * 0.9}rem` };
  switch (node.kind) {
    case "file":
      return (
        <div className={`tree-item ${node.path === activePath ? "active" : ""}`} style={style} onClick={() => onOpen(node.path)}>
          {node.name}
        </div>
      );
    case "dir":
      return (
        <>
          <div className="tree-item tree-dir" style={style} onClick={() => setOpen(!open)}>
            {open ? "▾" : "▸"} {node.name}
          </div>
          {open && node.children.map((c) => <Node key={c.path} node={c} depth={depth + 1} activePath={activePath} onOpen={onOpen} />)}
        </>
      );
  }
};

const FileTree = ({ nodes, activePath, onOpen }: Props) => (
  <div className="panel">
    <div className="panel-title">Files</div>
    <div className="panel-body">
      {nodes.map((n) => <Node key={n.path} node={n} depth={0} activePath={activePath} onOpen={onOpen} />)}
    </div>
  </div>
);

export default FileTree;
