import type { Example } from "../lib/figure.ts";
import BookPage from "./BookPage.tsx";

type Props = { readonly examples: readonly Example[]; readonly onOpen: (example: Example) => void };

const Gallery = ({ examples, onOpen }: Props) => (
  <main className="gallery">
    <h1>Example Gallery</h1>
    <div className="gallery-grid">
      {examples.map((example) => (
        <button key={example.slug} className="card" onClick={() => onOpen(example)}>
          <BookPage example={example} progress={null} forced={new Set()} />
          <span className="card-title">{example.title}</span>
          <span className="card-reference">Chapter {example.chapter}, Figure {example.figureNumber}</span>
        </button>
      ))}
    </div>
  </main>
);

export default Gallery;
