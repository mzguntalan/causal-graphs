import { useEffect, useState } from "react";
import * as api from "./api.ts";

const POLL_MS = 2000;

/** Whether the file on disk differs from `known`, the content last loaded or saved here. */
export const useChangedOnDisk = (path: string | null, known: string): boolean => {
  const [changed, setChanged] = useState(false);

  useEffect(() => {
    setChanged(false);
    if (path === null) return;
    let active = true;
    const check = async () => {
      const disk = await api.fetchFile(path).catch(() => null);
      if (active && disk !== null) setChanged(disk !== known);
    };
    void check();
    const timer = window.setInterval(() => void check(), POLL_MS);
    return () => { active = false; window.clearInterval(timer); };
  }, [path, known]);

  return changed;
};
