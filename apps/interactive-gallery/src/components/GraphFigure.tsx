import type { BCGNode, NodeId } from "../lib/bcg.ts";
import type { EdgeDrawing, Example, Region } from "../lib/figure.ts";
import {
  angleAt,
  connect,
  JOINT_RADIUS,
  NODE_RADIUS,
  pointAt,
  withArrow,
  type Curve,
  type Disc,
  type Point,
} from "../lib/geometry.ts";
import type { Run } from "../lib/simulate.ts";
import { SvgNodeLabel } from "./NodeLabel.tsx";

export type Progress = { readonly run: Run; readonly step: number };

type Props = {
  readonly example: Example;
  readonly progress: Progress | null;
  readonly forced: ReadonlySet<NodeId>;
};

type EdgeLines = { readonly stems: readonly Curve[]; readonly joint: Point | null; readonly main: Curve };

const CROSS_HALF_SIDE = 0.12;

const pathData = ([a, b, c, d]: Curve): string =>
  `M${a.x},${-a.y} C${b.x},${-b.y} ${c.x},${-c.y} ${d.x},${-d.y}`;
const pointList = (points: readonly Point[]): string => points.map(({ x, y }) => `${x},${-y}`).join(" ");
const nodeDisc = (center: Point): Disc => ({ center, radius: NODE_RADIUS });

const edgeLines = (
  drawing: EdgeDrawing,
  sources: readonly NodeId[],
  target: Disc,
  positionOf: (id: NodeId) => Point,
): EdgeLines => {
  switch (drawing.kind) {
    case "single":
      return { stems: [], joint: null, main: connect(nodeDisc(positionOf(sources[0]!)), target, drawing.bend) };
    case "joint": {
      const joint: Disc = { center: drawing.at, radius: JOINT_RADIUS };
      return {
        stems: sources.map((id) => connect(nodeDisc(positionOf(id)), joint, drawing.stemBends[id] ?? 0)),
        joint: drawing.at,
        main: connect(joint, target, drawing.bend),
      };
    }
  }
};

type SignalProps = { readonly lines: EdgeLines; readonly reach: number; readonly tone: "cause" | "block" };

/** The coloured band under an edge, drawn from the sources up to the fraction `reach`. */
const Signal = ({ lines, reach, tone }: SignalProps) => {
  const band = (curve: Curve, fraction: number, phase: string, key: string) => (
    <path
      key={key}
      d={pathData(curve)}
      pathLength={1}
      className={`signal signal-${tone} ${phase}`}
      style={{ strokeDashoffset: 1 - fraction }}
    />
  );
  const hasStems = lines.stems.length > 0;
  return (
    <>
      {lines.stems.map((stem, i) => band(stem, reach > 0 ? 1 : 0, "signal-stem", `stem-${i}`))}
      {band(lines.main, reach, hasStems ? "signal-after-stem" : "signal-direct", "main")}
    </>
  );
};

const RegionShape = ({ region }: { readonly region: Region }) => (
  <>
    <circle r={region.radius} className={`region region-${region.shade}`} />
    <text x={region.labelAt.x} y={-region.labelAt.y} className="region-label">{region.label}</text>
  </>
);

type NodeShapeProps = {
  readonly node: BCGNode;
  readonly at: Point;
  readonly on: boolean;
  readonly forced: boolean;
  readonly immediate: boolean;
};

const NodeShape = ({ node, at, on, forced, immediate }: NodeShapeProps) => {
  const controllable = node.kind === "nonFundamental" && node.observability === "controllable";
  const unobservable = node.kind === "nonFundamental" && node.observability === "unobservable";
  const classes = ["node", `node-${node.kind}`, on ? "node-on" : "", immediate ? "node-immediate" : ""].join(" ");
  return (
    <g className={classes} transform={`translate(${at.x},${-at.y})`}>
      {forced && <circle r={NODE_RADIUS + 0.12} className="node-forced" />}
      <circle r={NODE_RADIUS} className="node-disc" />
      {unobservable && <circle r={NODE_RADIUS} fill="url(#unobservable-shading)" />}
      {controllable && <circle r={NODE_RADIUS - 0.05} className="node-inner" />}
      <text className="node-label"><SvgNodeLabel id={node.id} /></text>
    </g>
  );
};

const GraphFigure = ({ example, progress, forced }: Props) => {
  const { graph, figure } = example;
  const positionOf = (id: NodeId): Point => figure.nodes[id]!;
  const reached = (step: number | undefined): boolean =>
    progress !== null && step !== undefined && step <= progress.step;

  const blocking = graph.blocking.map((edge) => {
    const drawing = figure.blocking[edge.id]!;
    const blocked = graph.causal.find((candidate) => candidate.id === edge.target)!;
    const blockedLine = edgeLines(
      figure.causal[blocked.id]!, blocked.sources, nodeDisc(positionOf(blocked.target)), positionOf,
    ).main;
    const cross = pointAt(blockedLine, drawing.position);
    const outcome = progress?.run.blocking.get(edge.id);
    return {
      edge,
      cross,
      angle: (-angleAt(blockedLine, drawing.position) * 180) / Math.PI,
      position: drawing.position,
      lines: edgeLines(drawing.path, edge.sources, { center: cross, radius: 0 }, positionOf),
      isBlocking: outcome?.status === "blocking" && reached(outcome.step),
    };
  });

  const causal = graph.causal.map((edge) => {
    const lines = edgeLines(
      figure.causal[edge.id]!, edge.sources, nodeDisc(positionOf(edge.target)), positionOf,
    );
    const outcome = progress?.run.causal.get(edge.id);
    const crosses = blocking.filter((b) => b.edge.target === edge.id && b.isBlocking).map((b) => b.position);
    const status = reached(outcome?.step) ? outcome!.status : "inactive";
    const reach = status === "active" ? 1 : status === "blocked" ? Math.min(...crosses) : 0;
    return { edge, lines, reach, ...withArrow(lines.main) };
  });

  const { halfWidth, halfHeight } = figure;
  return (
    <svg
      className="figure"
      viewBox={`${-halfWidth} ${-halfHeight} ${2 * halfWidth} ${2 * halfHeight}`}
      role="img"
      aria-label={example.title}
    >
      <defs>
        <pattern id="unobservable-shading" width="0.1" height="0.1" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
          <line x1="0.05" x2="0.05" y2="0.1" className="shading-line" />
        </pattern>
      </defs>
      {figure.regions.map((region) => <RegionShape key={region.label} region={region} />)}
      {causal.map(({ edge, lines, reach }) => <Signal key={edge.id} lines={lines} reach={reach} tone="cause" />)}
      {blocking.map(({ edge, lines, isBlocking }) => (
        <Signal key={edge.id} lines={lines} reach={isBlocking ? 1 : 0} tone="block" />
      ))}
      {causal.map(({ edge, lines, line, tip }) => (
        <g key={edge.id}>
          {lines.stems.map((stem, i) => <path key={i} d={pathData(stem)} className="causal-line" />)}
          {lines.joint && <circle cx={lines.joint.x} cy={-lines.joint.y} r={JOINT_RADIUS} className="joint" />}
          <path d={pathData(line)} className="causal-line" />
          <polygon points={pointList(tip)} className="arrow-tip" />
        </g>
      ))}
      {blocking.map(({ edge, lines, cross, angle }) => (
        <g key={edge.id}>
          {lines.stems.map((stem, i) => <path key={i} d={pathData(stem)} className="blocking-line" />)}
          {lines.joint && (
            <circle cx={lines.joint.x} cy={-lines.joint.y} r={JOINT_RADIUS} className="joint joint-blocking" />
          )}
          <path d={pathData(lines.main)} className="blocking-line" />
          <path
            d={`M${-CROSS_HALF_SIDE},${-CROSS_HALF_SIDE} L${CROSS_HALF_SIDE},${CROSS_HALF_SIDE} M${-CROSS_HALF_SIDE},${CROSS_HALF_SIDE} L${CROSS_HALF_SIDE},${-CROSS_HALF_SIDE}`}
            transform={`translate(${cross.x},${-cross.y}) rotate(${angle})`}
            className="cross"
          />
        </g>
      ))}
      {graph.nodes.map((node) => {
        const outcome = progress?.run.nodes.get(node.id);
        return (
          <NodeShape
            key={node.id}
            node={node}
            at={positionOf(node.id)}
            on={outcome?.state === "ON" && reached(outcome.step)}
            forced={forced.has(node.id)}
            immediate={outcome?.step === 0}
          />
        );
      })}
    </svg>
  );
};

export default GraphFigure;
