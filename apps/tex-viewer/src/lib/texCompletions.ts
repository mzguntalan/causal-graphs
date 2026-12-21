import { snippetCompletion, type Completion, type CompletionContext, type CompletionResult } from "@codemirror/autocomplete";

const COMMANDS: readonly string[] = [
  "section", "subsection", "subsubsection", "chapter", "paragraph", "label", "ref", "eqref", "cite",
  "textbf", "textit", "emph", "texttt", "underline", "footnote", "item", "usepackage", "documentclass",
  "newcommand", "renewcommand", "includegraphics", "caption", "centering", "frac", "sqrt", "sum", "prod",
  "int", "infty", "mathbb", "mathcal", "mathrm", "mathbf", "left", "right", "alpha", "beta", "gamma",
  "delta", "epsilon", "theta", "lambda", "mu", "sigma", "tau", "phi", "psi", "omega", "partial", "nabla",
  "cdot", "times", "leq", "geq", "neq", "approx", "sim", "propto", "to", "mid", "perp", "indep",
  "mathbb{E}", "operatorname", "hline", "maketitle", "tableofcontents", "title", "author", "date",
];

const ENVIRONMENTS: readonly string[] = [
  "equation", "equation*", "align", "align*", "itemize", "enumerate", "figure", "table", "tabular",
  "theorem", "lemma", "proof", "definition", "center", "document", "abstract", "verbatim", "tikzpicture",
];

const commandOptions: readonly Completion[] = [
  ...COMMANDS.map((c): Completion => ({ label: `\\${c}`, type: "keyword" })),
  ...ENVIRONMENTS.map((env) =>
    snippetCompletion(`\\begin{${env}}\n\t\${}\n\\end{${env}}`, { label: `\\begin{${env}}`, type: "class" }),
  ),
  snippetCompletion("\\frac{${num}}{${den}}", { label: "\\frac{}{}", type: "function" }),
];

const envOptions: readonly Completion[] = ENVIRONMENTS.map((e) => ({ label: e, type: "class" }));

export const texCompletions = (ctx: CompletionContext): CompletionResult | null => {
  const env = ctx.matchBefore(/\\(?:begin|end)\{[\w*]*/);
  if (env) return { from: env.from + env.text.indexOf("{") + 1, options: envOptions, validFor: /^[\w*]*$/ };
  const cmd = ctx.matchBefore(/\\[a-zA-Z]*/);
  if (!cmd || (cmd.from === cmd.to && !ctx.explicit)) return null;
  return { from: cmd.from, options: commandOptions, validFor: /^\\[a-zA-Z]*$/ };
};
