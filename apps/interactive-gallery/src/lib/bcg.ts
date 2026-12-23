export type NodeId = string;
export type EdgeId = string;
export type NonEmpty<T> = readonly [T, ...T[]];

/** `observability` encodes C ⊆ O ⊆ N: a controllable node is also observable. */
export type Observability = "unobservable" | "observable" | "controllable";

export type FundamentalNode = { readonly kind: "fundamental"; readonly id: NodeId; readonly p: number };
export type NonFundamentalNode = {
  readonly kind: "nonFundamental";
  readonly id: NodeId;
  readonly observability: Observability;
};
export type BCGNode = FundamentalNode | NonFundamentalNode;

export type CausalEdge = { readonly id: EdgeId; readonly sources: NonEmpty<NodeId>; readonly target: NodeId };
export type BlockingEdge = { readonly id: EdgeId; readonly sources: NonEmpty<NodeId>; readonly target: EdgeId };

export type BCG = {
  readonly nodes: readonly BCGNode[];
  readonly causal: readonly CausalEdge[];
  readonly blocking: readonly BlockingEdge[];
};

export type NodeState = "ON" | "OFF";
export type Signature = ReadonlyMap<NodeId, NodeState>;
export type Forcing = ReadonlyMap<NodeId, NodeState>;

export const isFundamental = (node: BCGNode): node is FundamentalNode => node.kind === "fundamental";
export const isControllable = (node: BCGNode): node is NonFundamentalNode =>
  node.kind === "nonFundamental" && node.observability === "controllable";

export const incomingEdges = (graph: BCG, node: NodeId): readonly CausalEdge[] =>
  graph.causal.filter((edge) => edge.target === node);

export const blockersOf = (graph: BCG, edge: EdgeId): readonly BlockingEdge[] =>
  graph.blocking.filter((blocker) => blocker.target === edge);

const dependencies = (graph: BCG, node: NodeId): readonly NodeId[] =>
  incomingEdges(graph, node).flatMap((edge) => [
    ...edge.sources,
    ...blockersOf(graph, edge.id).flatMap((blocker) => blocker.sources),
  ]);

const isAcyclic = (graph: BCG): boolean => {
  const removeSettled = (remaining: ReadonlySet<NodeId>): boolean => {
    const kept = new Set([...remaining].filter((id) => dependencies(graph, id).some((d) => remaining.has(d))));
    return kept.size === 0 || (kept.size < remaining.size && removeSettled(kept));
  };
  return removeSettled(new Set(graph.nodes.map((node) => node.id)));
};

/** The ways in which `graph` fails the definition of a BCG; empty when it is one. */
export const definitionErrors = (graph: BCG): readonly string[] => {
  const nodeIds = new Set(graph.nodes.map((node) => node.id));
  const edges = new Map(graph.causal.map((edge) => [edge.id, edge]));
  const allEdges = [...graph.causal, ...graph.blocking];
  const structural = [
    ...(nodeIds.size === graph.nodes.length ? [] : ["two nodes have the same id"]),
    ...(new Set(allEdges.map((edge) => edge.id)).size === allEdges.length ? [] : ["two edges have the same id"]),
    ...allEdges.flatMap((edge) =>
      edge.sources.filter((id) => !nodeIds.has(id)).map((id) => `${edge.id}: unknown source ${id}`),
    ),
    ...graph.causal.filter((edge) => !nodeIds.has(edge.target)).map((edge) => `${edge.id}: unknown target`),
    ...graph.blocking.filter((edge) => !edges.has(edge.target)).map((edge) => `${edge.id}: unknown target`),
  ];
  const conditions = [
    ...graph.nodes.flatMap((node) => {
      const hasIncoming = incomingEdges(graph, node.id).length > 0;
      if (isFundamental(node)) {
        return [
          ...(hasIncoming ? [`${node.id} is fundamental and has an incoming edge`] : []),
          ...(node.p >= 0 && node.p <= 1 ? [] : [`${node.id} has a probability outside [0, 1]`]),
        ];
      }
      return hasIncoming ? [] : [`${node.id} has no incoming causal edge`];
    }),
    ...graph.blocking
      .filter((blocker) => blocker.sources.some((id) => edges.get(blocker.target)?.sources.includes(id)))
      .map((blocker) => `${blocker.id} blocks an edge of which it shares a source`),
    ...(isAcyclic(graph) ? [] : ["the dependency graph has a cycle"]),
  ];
  return [...structural, ...conditions];
};
