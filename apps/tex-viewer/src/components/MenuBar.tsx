type Props = { readonly onCompile: () => void; readonly compiling: boolean };

const MenuBar = ({ onCompile, compiling }: Props) => (
  <header className="menubar">
    <span className="menubar-title">Causal Graphs</span>
    <button onClick={onCompile} disabled={compiling}>{compiling ? "Compiling…" : "Compile"}</button>
  </header>
);

export default MenuBar;
