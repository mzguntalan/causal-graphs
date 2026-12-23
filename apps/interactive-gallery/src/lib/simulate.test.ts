import assert from "node:assert/strict";
import { test } from "node:test";
import { definitionExample } from "../examples/definitionExample.ts";
import {
  blockersOf,
  definitionErrors,
  incomingEdges,
  isControllable,
  isFundamental,
  type BCG,
  type NodeId,
  type NodeState,
} from "./bcg.ts";
import { simulate } from "./simulate.ts";

const { graph } = definitionExample;
type Assignment = ReadonlyMap<NodeId, NodeState>;

const assignments = (ids: readonly NodeId[], options: readonly (NodeState | null)[]): readonly Assignment[] =>
  ids.reduce<readonly Assignment[]>(
    (partial, id) =>
      partial.flatMap((map) => options.map((option) => (option ? new Map([...map, [id, option]]) : map))),
    [new Map()],
  );

const signatures = assignments(graph.nodes.filter(isFundamental).map((n) => n.id), ["ON", "OFF"]);
const forcings = assignments(graph.nodes.filter(isControllable).map((n) => n.id), ["ON", "OFF", null]);

const isConsistent = (bcg: BCG, state: Assignment, forcing: Assignment): boolean => {
  const allOn = (ids: readonly NodeId[]) => ids.every((id) => state.get(id) === "ON");
  return bcg.nodes
    .filter((node) => !isFundamental(node))
    .every(({ id }) => {
      const caused = incomingEdges(bcg, id).some(
        (edge) => allOn(edge.sources) && !blockersOf(bcg, edge.id).some((blocker) => allOn(blocker.sources)),
      );
      return state.get(id) === (forcing.get(id) ?? (caused ? "ON" : "OFF"));
    });
};

test("the example satisfies the definition of a BCG", () => {
  assert.deepEqual(definitionErrors(graph), []);
});

test("a cycle and a self-blocking edge are reported", () => {
  const cyclic: BCG = { ...graph, causal: [...graph.causal, { id: "a-h", sources: ["a"], target: "h" }] };
  const selfBlocking: BCG = { ...graph, blocking: [{ id: "x", sources: ["f2"], target: "f2-b" }] };
  assert.equal(definitionErrors(cyclic).length, 1);
  assert.equal(definitionErrors(selfBlocking).length, 1);
});

test("every run ends in the state that is consistent under the forcing", () => {
  assert.equal(signatures.length * forcings.length, 24);
  signatures.forEach((signature) =>
    forcings.forEach((forcing) => {
      const run = simulate(graph, signature, forcing);
      const state = new Map([...run.nodes].map(([id, outcome]) => [id, outcome.state]));
      assert.ok(isConsistent(graph, state, forcing));
      signature.forEach((value, id) => assert.equal(state.get(id), value));
    }),
  );
});
