import { useEffect, useState } from "react";
import type { BCG, Forcing, Signature } from "./bcg.ts";
import { sampleSignature, simulate, type Run } from "./simulate.ts";

const STEP_MILLISECONDS = 1000;

export type Simulation =
  | { readonly kind: "idle" }
  | { readonly kind: "started"; readonly count: number; readonly signature: Signature; readonly run: Run; readonly step: number };

export type SimulationControls = {
  readonly simulation: Simulation;
  readonly start: () => void;
  readonly replay: () => void;
  readonly reset: () => void;
};

export const isPlaying = (simulation: Simulation): boolean =>
  simulation.kind === "started" && simulation.step < simulation.run.lastStep;

export const useSimulation = (graph: BCG, forcing: Forcing): SimulationControls => {
  const [simulation, setSimulation] = useState<Simulation>({ kind: "idle" });
  const playing = isPlaying(simulation);
  const count = simulation.kind === "started" ? simulation.count : 0;

  useEffect(() => {
    if (!playing) return;
    const timer = setInterval(
      () => setSimulation((s) => (isPlaying(s) && s.kind === "started" ? { ...s, step: s.step + 1 } : s)),
      STEP_MILLISECONDS,
    );
    return () => clearInterval(timer);
  }, [playing, count]);

  const begin = (signature: Signature): void =>
    setSimulation({ kind: "started", count: count + 1, signature, run: simulate(graph, signature, forcing), step: 0 });

  return {
    simulation,
    start: () => begin(sampleSignature(graph, Math.random)),
    replay: () => simulation.kind === "started" && begin(simulation.signature),
    reset: () => setSimulation({ kind: "idle" }),
  };
};
