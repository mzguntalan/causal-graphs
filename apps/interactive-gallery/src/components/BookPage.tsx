import type { NodeId } from "../lib/bcg.ts";
import type { Example } from "../lib/figure.ts";
import GraphFigure, { type Progress } from "./GraphFigure.tsx";
import MathText from "./MathText.tsx";

type Props = {
  readonly example: Example;
  readonly progress: Progress | null;
  readonly forced: ReadonlySet<NodeId>;
};

const A4_WIDTH = 21;

/** An A4 page with the figure at its printed size and its caption. Spans keep it valid inside a button. */
const BookPage = ({ example, progress, forced }: Props) => (
  <span className="page">
    <span className="page-text">
      <span className="page-figure" style={{ width: `${(200 * example.figure.halfWidth) / A4_WIDTH}cqw` }}>
        <GraphFigure example={example} progress={progress} forced={forced} />
      </span>
      <span className="page-caption">
        Figure {example.figureNumber}: <MathText text={example.caption} />
      </span>
    </span>
  </span>
);

export default BookPage;
