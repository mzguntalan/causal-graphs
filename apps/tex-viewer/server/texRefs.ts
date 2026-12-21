/** Pure helpers for keeping \input / \include references consistent. */

const stripTex = (p: string): string => p.replace(/\.tex$/, "");
const escapeRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

/** Rewrite every \input{from} / \include{from} (with or without .tex) to point at `to`. */
export const rewriteRefs = (source: string, from: string, to: string): string => {
  const re = new RegExp(String.raw`\\(input|include)\{${escapeRe(stripTex(from))}(\.tex)?\}`, "g");
  return source.replace(re, (_m, cmd: string) => `\\${cmd}{${stripTex(to)}}`);
};

/** Insert `\input{path}` after the last existing chapter input, else before \end{document}. */
export const appendInput = (main: string, path: string): string => {
  const line = `\\input{${stripTex(path)}}`;
  const lines = main.split("\n");
  const lastInput = lines.reduce((acc, l, i) => (/^\s*\\(input|include)\{chapters\//.test(l) ? i : acc), -1);
  const endDoc = lines.findIndex((l) => /^\s*\\end\{document\}/.test(l));
  const at = lastInput >= 0 ? lastInput + 1 : endDoc >= 0 ? endDoc : lines.length;
  return [...lines.slice(0, at), line, ...lines.slice(at)].join("\n");
};

/** "My Chapter" -> "my-chapter" */
export const slugify = (name: string): string =>
  name.trim().toLowerCase().replace(/\.tex$/, "").replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");

export const chapterTemplate = (title: string): string =>
  `\\chapter{${title}}\n\\label{ch:${slugify(title)}}\n\n\\section{Introduction}\n\n`;
