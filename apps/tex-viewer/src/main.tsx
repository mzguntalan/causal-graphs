import { createRoot } from "react-dom/client";
import App from "./App.tsx";
import SessionGate from "./components/SessionGate.tsx";
import "./styles.css";

createRoot(document.getElementById("root")!).render(
  <SessionGate>
    <App />
  </SessionGate>,
);
