/** Extract the sectioning structure of a LaTeX document. */

export const SECTION_LEVELS = ["part", "chapter", "section", "subsection", "subsubsection", "paragraph"] as const;
export type SectionLevel = (typeof SECTION_LEVELS)[number];

export type OutlineEntry = {
  readonly level: SectionLevel;
  readonly depth: number;
  readonly title: string;
  readonly line: number; // 1-based
};

const SECTION_RE = new RegExp(String.raw`^\s*\\(${SECTION_LEVELS.join("|")})\*?\s*(?:\[[^\]]*\])?\{([^}]*)\}`);

const parseLine = (text: string, index: number): OutlineEntry | null => {
  const m = SECTION_RE.exec(text.replace(/(?<!\\)%.*$/, ""));
  if (!m) return null;
  const level = m[1] as SectionLevel;
  return { level, depth: SECTION_LEVELS.indexOf(level), title: m[2] ?? "", line: index + 1 };
};

export const outline = (source: string): readonly OutlineEntry[] =>
  source.split("\n").flatMap((l, i) => parseLine(l, i) ?? []);
