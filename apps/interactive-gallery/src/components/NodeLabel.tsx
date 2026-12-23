import type { NodeId } from "../lib/bcg.ts";

type Props = { readonly id: NodeId };

const parts = (id: NodeId): { readonly name: string; readonly index: string } => {
  const match = /^(\D+)(\d*)$/.exec(id);
  return { name: match?.[1] ?? id, index: match?.[2] ?? "" };
};

export const SvgNodeLabel = ({ id }: Props) => {
  const { name, index } = parts(id);
  return (
    <>
      <tspan className="math-name">{name}</tspan>
      {index && <tspan className="math-index" dy="0.09" dx="0.01">{index}</tspan>}
    </>
  );
};

export const NodeLabel = ({ id }: Props) => {
  const { name, index } = parts(id);
  return (
    <span className="math">
      <i>{name}</i>
      {index && <sub>{index}</sub>}
    </span>
  );
};
