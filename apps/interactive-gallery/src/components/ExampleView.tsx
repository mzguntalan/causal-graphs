import { useState } from "react";
import { isControllable, isFundamental, type Forcing, type NodeId, type NodeState } from "../lib/bcg.ts";
import type { Example } from "../lib/figure.ts";
import { isPlaying, useSimulation, type Simulation } from "../lib/useSimulation.ts";
import BookPage from "./BookPage.tsx";
import { NodeLabel } from "./NodeLabel.tsx";

type Props = { readonly example: Example };
type ForcingChoice = NodeState | "free";

const choices: readonly ForcingChoice[] = ["free", "ON", "OFF"];

const withChoice = (forcing: Forcing, id: NodeId, choice: ForcingChoice): Forcing => {
  const others = [...forcing].filter(([forced]) => forced !== id);
  return new Map(choice === "free" ? others : [...others, [id, choice]]);
};

const shownState = (simulation: Simulation, id: NodeId): NodeState | "–" => {
  if (simulation.kind === "idle") return "–";
  const outcome = simulation.run.nodes.get(id);
  return outcome && outcome.step <= simulation.step ? outcome.state : "–";
};

const statusText = (simulation: Simulation): string =>
  simulation.kind === "idle"
    ? "Not simulated yet"
    : `Step ${simulation.step} of ${simulation.run.lastStep}${isPlaying(simulation) ? "" : ", finished"}`;

const ExampleView = ({ example }: Props) => {
  const { graph } = example;
  const [forcing, setForcing] = useState<Forcing>(new Map());
  const { simulation, start, replay, reset } = useSimulation(graph, forcing);
  const controllable = graph.nodes.filter(isControllable);

  const force = (id: NodeId, choice: ForcingChoice): void => {
    setForcing(withChoice(forcing, id, choice));
    reset();
  };

  return (
    <main className="example">
      <section className="example-stage">
        <div className="toolbar">
          <button className="primary" onClick={start}>Simulate</button>
          <button onClick={replay} disabled={simulation.kind === "idle"}>Replay</button>
          <button onClick={reset} disabled={simulation.kind === "idle"}>Reset</button>
          <span className="toolbar-status" role="status">{statusText(simulation)}</span>
        </div>
        <div className="desk">
          <BookPage
            key={simulation.kind === "started" ? simulation.count : "idle"}
            example={example}
            progress={simulation.kind === "started" ? simulation : null}
            forced={new Set(forcing.keys())}
          />
        </div>
      </section>
      <aside className="side">
        <h2>{example.title}</h2>
        <p>{example.note}</p>
        <h3>Nodes</h3>
        <table>
          <thead><tr><th>Node</th><th>P(ON)</th><th>State</th></tr></thead>
          <tbody>
            {graph.nodes.map((node) => {
              const state = shownState(simulation, node.id);
              return (
                <tr key={node.id}>
                  <td><NodeLabel id={node.id} /></td>
                  <td>{isFundamental(node) ? node.p : ""}</td>
                  <td><span className={`state state-${state === "–" ? "unknown" : state}`}>{state}</span></td>
                </tr>
              );
            })}
          </tbody>
        </table>
        {controllable.length > 0 && <h3>Forcing</h3>}
        {controllable.map((node) => (
          <div key={node.id} className="forcing">
            <NodeLabel id={node.id} />
            {choices.map((choice) => (
              <button
                key={choice}
                className={(forcing.get(node.id) ?? "free") === choice ? "active" : ""}
                aria-pressed={(forcing.get(node.id) ?? "free") === choice}
                onClick={() => force(node.id, choice)}
              >
                {choice}
              </button>
            ))}
          </div>
        ))}
      </aside>
    </main>
  );
};

export default ExampleView;
