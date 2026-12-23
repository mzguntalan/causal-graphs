import type { BCG, EdgeId, NodeId } from "./bcg.ts";
import type { Point } from "./geometry.ts";

export type EdgeDrawing =
  | { readonly kind: "single"; readonly bend: number }
  | {
      readonly kind: "joint";
      readonly at: Point;
      readonly stemBends: Readonly<Record<NodeId, number>>;
      readonly bend: number;
    };

/** `position` is where the cross lies along the blocked edge, from 0 to 1. */
export type BlockingDrawing = { readonly position: number; readonly path: EdgeDrawing };

/** A disc; regions are drawn in order, so listing them from the largest makes shells. */
export type Region = {
  readonly radius: number;
  readonly shade: "none" | "light" | "medium";
  readonly label: string;
  readonly labelAt: Point;
};

export type Figure = {
  readonly halfWidth: number;
  readonly halfHeight: number;
  readonly regions: readonly Region[];
  readonly nodes: Readonly<Record<NodeId, Point>>;
  readonly causal: Readonly<Record<EdgeId, EdgeDrawing>>;
  readonly blocking: Readonly<Record<EdgeId, BlockingDrawing>>;
};

export type Example = {
  readonly slug: string;
  readonly title: string;
  readonly chapter: number;
  readonly figureNumber: string;
  /** The caption in the book, with formulas between dollar signs. */
  readonly caption: string;
  readonly note: string;
  readonly graph: BCG;
  readonly figure: Figure;
};
