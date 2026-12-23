import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdir } from "node:fs/promises";
import path from "node:path";
import type { CompileResult } from "../shared/types.ts";

type RunResult = { readonly code: number; readonly output: string };

export const run = (cmd: string, args: readonly string[], cwd: string): Promise<RunResult> =>
  new Promise((resolve) => {
    const child = spawn(cmd, args, { cwd });
    const chunks: string[] = [];
    child.stdout.on("data", (d: Buffer) => chunks.push(d.toString()));
    child.stderr.on("data", (d: Buffer) => chunks.push(d.toString()));
    child.on("close", (code) => resolve({ code: code ?? 1, output: chunks.join("") }));
  });

export const buildDir = (filesDir: string): string => path.join(filesDir, "build");
export const pdfPath = (filesDir: string): string => path.join(buildDir(filesDir), "main.pdf");

const usesBiber = (filesDir: string): boolean => existsSync(path.join(buildDir(filesDir), "main.bcf"));

const runBiber = (filesDir: string): Promise<RunResult> =>
  run("biber", ["--input-directory=build", "--output-directory=build", "main"], filesDir);

/** Compile files/main.tex -> files/build/main.pdf (two passes for refs/toc, with biber in between). Serialized. */
const makeCompiler = (filesDir: string) => {
  let queue: Promise<CompileResult> = Promise.resolve({ ok: true, durationMs: 0 });
  const once = async (): Promise<CompileResult> => {
    const start = Date.now();
    await mkdir(buildDir(filesDir), { recursive: true });
    const args = ["-synctex=1", "-interaction=nonstopmode", "-halt-on-error", "-output-directory=build", "main.tex"] as const;
    const first = await run("pdflatex", args, filesDir);
    const bibliography = first.code === 0 && usesBiber(filesDir) ? await runBiber(filesDir) : first;
    const final = bibliography.code === 0 ? await run("pdflatex", args, filesDir) : bibliography;
    const durationMs = Date.now() - start;
    return final.code === 0 ? { ok: true, durationMs } : { ok: false, durationMs, log: final.output.slice(-4000) };
  };
  return (): Promise<CompileResult> => (queue = queue.then(once, once));
};

export default makeCompiler;
