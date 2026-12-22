import { RefreshIcon } from "./Icons.tsx";

type Props = {
  readonly onCompile: () => void;
  readonly compiling: boolean;
  readonly onRefresh: () => void;
};

const MenuBar = ({ onCompile, compiling, onRefresh }: Props) => (
  <header className="menubar">
    <span className="menubar-title">Causal Graphs</span>
    <button onClick={onCompile} disabled={compiling}>{compiling ? "Compiling…" : "Compile"}</button>
    <button className="icon-button" onClick={onRefresh} title="Refresh files" aria-label="Refresh files"><RefreshIcon /></button>
  </header>
);

export default MenuBar;
