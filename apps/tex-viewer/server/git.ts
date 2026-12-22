import { execFile } from "node:child_process";
import path from "node:path";
import type { GitBase } from "../shared/types.ts";

const gitShow = (repoDir: string, relPath: string): Promise<string | null> =>
  new Promise((resolve) => {
    execFile("git", ["show", `HEAD:${relPath}`], { cwd: repoDir, maxBuffer: 64 * 1024 * 1024 },
      (err, stdout) => resolve(err ? null : stdout));
  });

export const headVersion = async (repoDir: string, absPath: string): Promise<GitBase> => {
  const relPath = path.relative(repoDir, absPath).split(path.sep).join("/");
  const content = await gitShow(repoDir, relPath);
  return content === null ? { kind: "untracked" } : { kind: "tracked", content };
};
