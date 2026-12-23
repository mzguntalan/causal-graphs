import ExampleView from "./components/ExampleView.tsx";
import Gallery from "./components/Gallery.tsx";
import { examples } from "./examples/index.ts";
import { useRoute } from "./lib/useRoute.ts";

const App = () => {
  const [route, go] = useRoute();
  const example = route.kind === "example" ? examples.find(({ slug }) => slug === route.slug) : undefined;
  return (
    <div className="app">
      <header className="menubar">
        <span className="menubar-title">Causal Graphs</span>
        {example && <button onClick={() => go({ kind: "gallery" })}>Example Gallery</button>}
      </header>
      {example ? (
        <ExampleView key={example.slug} example={example} />
      ) : (
        <Gallery examples={examples} onOpen={({ slug }) => go({ kind: "example", slug })} />
      )}
    </div>
  );
};

export default App;
