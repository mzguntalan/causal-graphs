import { useCallback, useEffect, useState } from "react";
import type { SessionEvent } from "../../shared/types.ts";
import { claimSession } from "./api.ts";

export type SessionState = "connecting" | "active" | "inactive";

const ID_KEY = "tex-viewer-session-id";

/** Per-tab id; survives reloads of the same tab (sessionStorage), differs across tabs. */
const tabId = (): string => {
  const existing = sessionStorage.getItem(ID_KEY);
  if (existing) return existing;
  // crypto.randomUUID needs a secure context (https/localhost); plain http over the tailnet lacks it.
  const id = Array.from(crypto.getRandomValues(new Uint8Array(16)), (b) => b.toString(16).padStart(2, "0")).join("");
  sessionStorage.setItem(ID_KEY, id);
  return id;
};

export const useSession = (): { readonly state: SessionState; readonly claim: () => void } => {
  const [id] = useState(tabId);
  const [state, setState] = useState<SessionState>("connecting");

  useEffect(() => {
    const es = new EventSource(`/api/session?id=${encodeURIComponent(id)}`);
    es.onmessage = (e: MessageEvent<string>) => setState((JSON.parse(e.data) as SessionEvent).status);
    return () => es.close();
  }, [id]);

  const claim = useCallback(() => void claimSession(id), [id]);
  return { state, claim };
};
