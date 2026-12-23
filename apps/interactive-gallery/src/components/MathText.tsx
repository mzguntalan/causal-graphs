type Props = { readonly text: string };

const isLatin = (piece: string): boolean => /^[a-z]+$/i.test(piece);

const Formula = ({ source }: { readonly source: string }) => (
  <span className="formula">
    {source.split(/(_\d+|[a-z]+)/i).map((piece, i) =>
      piece.startsWith("_") ? <sub key={i}>{piece.slice(1)}</sub> : isLatin(piece) ? <i key={i}>{piece}</i> : piece,
    )}
  </span>
);

/** Text in which `$...$` is set as a formula: letters in italics, `_1` as a subscript. */
const MathText = ({ text }: Props) => (
  <>{text.split("$").map((piece, i) => (i % 2 === 1 ? <Formula key={i} source={piece} /> : piece))}</>
);

export default MathText;
