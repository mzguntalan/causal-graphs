import type { ReactNode } from "react";
import { useSession } from "../lib/session.ts";

/** Renders children only in the single active tab; other tabs get an "open here" prompt. */
const SessionGate = ({ children }: { readonly children: ReactNode }) => {
  const { state, claim } = useSession();
  switch (state) {
    case "active":
      return <>{children}</>;
    case "connecting":
      return <div className="gate"><div className="muted">Connecting…</div></div>;
    case "inactive":
      return (
        <div className="gate">
          <div className="gate-box">
            <div>The editor is open in another place.</div>
            <button onClick={claim}>Open here</button>
          </div>
        </div>
      );
  }
};

export default SessionGate;
