#!/usr/bin/env bash
# Run from the package root, in a directory outside Dropbox. Needs elan (toolchain in lean-toolchain) and network or a Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake lean Lean/Audit/ReviewerCheck.lean
T=$(mktemp -d)
cat > "$T/solution_axioms.lean" <<'LEAN'
import Solution
#print axioms StableMarriageF6Order.max_stable_matchings_six
LEAN
lake env lean "$T/solution_axioms.lean"
scripts/palomar_precheck.sh
