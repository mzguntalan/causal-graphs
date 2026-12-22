import { RefreshIcon } from "./Icons.tsx";

type Props = {
  readonly onCompile: () => void;
  readonly compiling: boolean;
  readonly onRefresh: () => void;
  /** The open file changed on disk since it was loaded. */
  readonly changedOnDisk: boolean;
};

const MenuBar = ({ onCompile, compiling, onRefresh, changedOnDisk }: Props) => {
  const refreshLabel = changedOnDisk ? "File changed on disk — refresh to load it" : "Refresh files";
  return (
  <header className="menubar">
    <span className="menubar-title">Causal Graphs</span>
    <button onClick={onCompile} disabled={compiling}>{compiling ? "Compiling…" : "Compile"}</button>
    <button className={`icon-button${changedOnDisk ? " stale" : ""}`} onClick={onRefresh} title={refreshLabel} aria-label={refreshLabel}><RefreshIcon /></button>
  </header>
  );
};

export default MenuBar;
