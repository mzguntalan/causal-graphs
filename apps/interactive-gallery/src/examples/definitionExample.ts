import type { Example } from "../lib/figure.ts";
import { polar } from "../lib/geometry.ts";

export const definitionExample: Example = {
  slug: "definition",
  title: "Binary Causal Graph",
  chapter: 1,
  figureNumber: "1.4",
  caption:
    "A BCG with $ℱ = {f_1, f_2, f_3}$, $𝒩 = {h, a, b, c}$, $𝒪 = {a, b, c}$ and $𝒞 = {a}$. From the centre outwards, the three shells contain the fundamental nodes (grey), the unobservable non-fundamental nodes (diagonally shaded) and the observable nodes (white). The controllable node $a$ is drawn with a double line. The causal edges are the joint edge $({f_1, f_2}, h)$ and the edges $(h, a)$, $(f_2, b)$, $(f_3, b)$, $(f_3, c)$. The blocking edge $(h, (f_2, b))$ is drawn as a line ending in a cross on the edge $(f_2, b)$.",
  note: "The book does not give probabilities for this figure. Here each fundamental node is ON with probability 1/2.",
  graph: {
    nodes: [
      { kind: "fundamental", id: "f1", p: 0.5 },
      { kind: "fundamental", id: "f2", p: 0.5 },
      { kind: "fundamental", id: "f3", p: 0.5 },
      { kind: "nonFundamental", id: "h", observability: "unobservable" },
      { kind: "nonFundamental", id: "a", observability: "controllable" },
      { kind: "nonFundamental", id: "b", observability: "observable" },
      { kind: "nonFundamental", id: "c", observability: "observable" },
    ],
    causal: [
      { id: "f1f2-h", sources: ["f1", "f2"], target: "h" },
      { id: "h-a", sources: ["h"], target: "a" },
      { id: "f2-b", sources: ["f2"], target: "b" },
      { id: "f3-b", sources: ["f3"], target: "b" },
      { id: "f3-c", sources: ["f3"], target: "c" },
    ],
    blocking: [{ id: "h-f2b", sources: ["h"], target: "f2-b" }],
  },
  figure: {
    halfWidth: 4.6,
    halfHeight: 4.6,
    regions: [
      { radius: 4.35, shade: "none", label: "𝒪", labelAt: polar(55, 3.65) },
      { radius: 2.95, shade: "light", label: "𝒩 ∖ 𝒪", labelAt: polar(55, 2.25) },
      { radius: 1.55, shade: "medium", label: "ℱ", labelAt: polar(35, 1.25) },
    ],
    nodes: {
      f1: polar(90, 0.8),
      f2: polar(210, 0.8),
      f3: polar(330, 0.8),
      h: polar(150, 2.4),
      a: polar(140, 3.65),
      b: polar(265, 3.65),
      c: polar(10, 3.65),
    },
    causal: {
      "f1f2-h": { kind: "joint", at: polar(150, 1.3), stemBends: { f1: -15, f2: 15 }, bend: 0 },
      "h-a": { kind: "single", bend: 0 },
      "f2-b": { kind: "single", bend: -10 },
      "f3-b": { kind: "single", bend: 10 },
      "f3-c": { kind: "single", bend: -10 },
    },
    blocking: { "h-f2b": { position: 0.5, path: { kind: "single", bend: -10 } } },
  },
};
