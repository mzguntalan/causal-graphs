import {
  blockersOf,
  incomingEdges,
  isFundamental,
  type BCG,
  type CausalEdge,
  type EdgeId,
  type Forcing,
  type NodeId,
  type NodeState,
  type Signature,
} from "./bcg.ts";

/** `step` is the step of the propagation at which the value becomes known. */
export type NodeOutcome = { readonly state: NodeState; readonly step: number };
export type CausalOutcome = { readonly status: "active" | "blocked" | "inactive"; readonly step: number };
export type BlockingOutcome = { readonly status: "blocking" | "inactive"; readonly step: number };

export type Run = {
  readonly nodes: ReadonlyMap<NodeId, NodeOutcome>;
  readonly causal: ReadonlyMap<EdgeId, CausalOutcome>;
  readonly blocking: ReadonlyMap<EdgeId, BlockingOutcome>;
  readonly lastStep: number;
};

export const sampleSignature = (graph: BCG, random: () => number): Signature =>
  new Map(graph.nodes.filter(isFundamental).map((node) => [node.id, random() < node.p ? "ON" : "OFF"]));

const nodeOutcome = (incoming: readonly CausalOutcome[]): NodeOutcome => {
  const activeSteps = incoming.filter((edge) => edge.status === "active").map((edge) => edge.step);
  return activeSteps.length > 0
    ? { state: "ON", step: Math.min(...activeSteps) }
    : { state: "OFF", step: Math.max(...incoming.map((edge) => edge.step)) };
};

/**
 * Breadth-first propagation. An edge is decided one step after its sources and the sources of its
 * blocking edges, so a node is turned ON by its first active edge and never changes afterwards.
 */
export const simulate = (graph: BCG, signature: Signature, forcing: Forcing): Run => {
  const known = new Map<NodeId, NodeOutcome>();

  const outcomeOf = (id: NodeId): NodeOutcome => {
    const cached = known.get(id);
    if (cached) return cached;
    const given = signature.get(id) ?? forcing.get(id);
    const outcome: NodeOutcome = given
      ? { state: given, step: 0 }
      : nodeOutcome(incomingEdges(graph, id).map(causalOutcome));
    known.set(id, outcome);
    return outcome;
  };

  const sourcesOutcome = (sources: readonly NodeId[]): { readonly allOn: boolean; readonly step: number } => {
    const outcomes = sources.map(outcomeOf);
    return {
      allOn: outcomes.every((outcome) => outcome.state === "ON"),
      step: Math.max(...outcomes.map((outcome) => outcome.step)),
    };
  };

  const causalOutcome = (edge: CausalEdge): CausalOutcome => {
    const sources = sourcesOutcome(edge.sources);
    const blockers = blockersOf(graph, edge.id).map((blocker) => sourcesOutcome(blocker.sources));
    const blocked = blockers.some((blocker) => blocker.allOn);
    return {
      status: !sources.allOn ? "inactive" : blocked ? "blocked" : "active",
      step: 1 + Math.max(sources.step, ...blockers.map((blocker) => blocker.step)),
    };
  };

  const nodes = new Map(graph.nodes.map((node) => [node.id, outcomeOf(node.id)]));
  const causal = new Map(graph.causal.map((edge) => [edge.id, causalOutcome(edge)]));
  const blocking = new Map(
    graph.blocking.map((edge): [EdgeId, BlockingOutcome] => {
      const { allOn, step } = sourcesOutcome(edge.sources);
      return [edge.id, { status: allOn ? "blocking" : "inactive", step: step + 1 }];
    }),
  );
  const steps = [...nodes.values(), ...causal.values(), ...blocking.values()].map((outcome) => outcome.step);
  return { nodes, causal, blocking, lastStep: Math.max(0, ...steps) };
};
