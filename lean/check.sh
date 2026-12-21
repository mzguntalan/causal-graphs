#!/usr/bin/env bash
# Check every `% lean: <Decl>` annotation in files/**/*.tex:
#   * the Lean project builds,
#   * each referenced declaration exists,
#   * it does not depend on `sorryAx` (i.e. it is fully proven).
# `% lean: TODO` marks a statement not yet formalised (reported, not a failure).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
ROOT=..

lake build >/dev/null

mapfile -t REFS < <(grep -rhoP '%\s*lean:\s*\K\S+' "$ROOT/files" --include='*.tex' | sort -u)
TODOS=$( (grep -rcP '%\s*lean:\s*TODO' "$ROOT/files" --include='*.tex' || true) | awk -F: '{s+=$2} END {print s+0}' || true)
DECLS=()
for r in "${REFS[@]}"; do [[ "$r" != TODO ]] && DECLS+=("$r"); done

TMP=$(mktemp --suffix=.lean)
trap 'rm -f "$TMP"' EXIT
{ echo "import CausalGraphs"; for d in "${DECLS[@]}"; do echo "#print axioms $d"; done; } > "$TMP"
OUT=$(lake env lean "$TMP" 2>&1 || true)

FAIL=0
for d in "${DECLS[@]}"; do
  if grep -q "unknown \(identifier\|constant\) '$d'" <<<"$OUT"; then echo "✗ $d  (not found)"; FAIL=1
  elif grep -A3 "'$d' depends on axioms" <<<"$OUT" | grep -q sorryAx; then echo "✗ $d  (uses sorry)"; FAIL=1
  else echo "✓ $d"; fi
done
echo "— ${#DECLS[@]} verified reference(s), $TODOS TODO(s)"
exit $FAIL
