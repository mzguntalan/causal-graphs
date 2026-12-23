/** Figure coordinates follow TikZ: centimetres, y pointing up, angles in degrees anticlockwise. */
export type Point = { readonly x: number; readonly y: number };
export type Disc = { readonly center: Point; readonly radius: number };
export type Curve = readonly [Point, Point, Point, Point];

export const NODE_RADIUS = 0.4;
export const JOINT_RADIUS = 0.062;
const ARROW_LENGTH = 0.25;
const ARROW_HALF_WIDTH = 0.094;
const ARROW_INSET = 0.081;

const radians = (degrees: number): number => (degrees * Math.PI) / 180;
const distance = (a: Point, b: Point): number => Math.hypot(b.x - a.x, b.y - a.y);
const lerp = (a: Point, b: Point, t: number): Point => ({ x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t });
const move = (from: Point, angle: number, length: number): Point => ({
  x: from.x + Math.cos(angle) * length,
  y: from.y + Math.sin(angle) * length,
});

export const polar = (degrees: number, radius: number): Point => move({ x: 0, y: 0 }, radians(degrees), radius);

/** TikZ's `to[bend left=bend]`; a negative `bend` bends right. */
export const connect = (from: Disc, to: Disc, bend: number): Curve => {
  const direction = Math.atan2(to.center.y - from.center.y, to.center.x - from.center.x);
  const leaving = direction + radians(bend);
  const arriving = direction + Math.PI - radians(bend);
  const start = move(from.center, leaving, from.radius);
  const end = move(to.center, arriving, to.radius);
  const reach = 0.3915 * distance(start, end);
  return [start, move(start, leaving, reach), move(end, arriving, reach), end];
};

const split = ([a, b, c, d]: Curve, t: number): { readonly head: Curve; readonly at: Point } => {
  const [ab, bc, cd] = [lerp(a, b, t), lerp(b, c, t), lerp(c, d, t)];
  const [abc, bcd] = [lerp(ab, bc, t), lerp(bc, cd, t)];
  const at = lerp(abc, bcd, t);
  return { head: [a, ab, abc, at], at };
};

export const pointAt = (curve: Curve, t: number): Point => split(curve, t).at;

export const angleAt = (curve: Curve, t: number): number => {
  const before = pointAt(curve, Math.max(0, t - 0.01));
  const after = pointAt(curve, Math.min(1, t + 0.01));
  return Math.atan2(after.y - before.y, after.x - before.x);
};

const parameterBeforeEnd = (curve: Curve, gap: number): number => {
  const search = (low: number, high: number, rounds: number): number => {
    const middle = (low + high) / 2;
    if (rounds === 0) return middle;
    return distance(pointAt(curve, middle), curve[3]) > gap
      ? search(middle, high, rounds - 1)
      : search(low, middle, rounds - 1);
  };
  return search(0, 1, 20);
};

/** The curve cut at the back of its arrow tip, and the outline of TikZ's `Stealth` tip. */
export const withArrow = (curve: Curve): { readonly line: Curve; readonly tip: readonly Point[] } => {
  const line = split(curve, parameterBeforeEnd(curve, ARROW_LENGTH - ARROW_INSET)).head;
  const end = curve[3];
  const angle = Math.atan2(end.y - line[3].y, end.x - line[3].x);
  const back = move(end, angle + Math.PI, ARROW_LENGTH);
  return {
    line,
    tip: [
      end,
      move(back, angle + Math.PI / 2, ARROW_HALF_WIDTH),
      line[3],
      move(back, angle - Math.PI / 2, ARROW_HALF_WIDTH),
    ],
  };
};
