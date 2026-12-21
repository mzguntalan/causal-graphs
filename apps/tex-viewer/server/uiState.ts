import { readFile, writeFile } from "node:fs/promises";
import type { UiState } from "../shared/types.ts";

const EMPTY: UiState = { lastFile: null };

const isUiState = (v: unknown): v is UiState =>
  typeof v === "object" && v !== null &&
  ((v as UiState).lastFile === null || typeof (v as UiState).lastFile === "string");

export const loadUiState = (file: string): Promise<UiState> =>
  readFile(file, "utf8").then((t) => { const v: unknown = JSON.parse(t); return isUiState(v) ? v : EMPTY; }, () => EMPTY);

export const saveUiState = (file: string, state: UiState): Promise<void> =>
  writeFile(file, JSON.stringify(state, null, 2), "utf8");

export { isUiState };
