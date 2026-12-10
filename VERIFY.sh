#!/usr/bin/env bash
# Run from the package root, in a directory outside Dropbox. Needs elan (toolchain in lean-toolchain) and network or a Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake lean Lean/Audit/ReviewerCheck.lean
cat > /tmp/f6_solution_axioms.lean <<'LEAN'
import Solution
#print axioms StableMarriageF6Order.exists_profile_with_48_stable_matchings
#print axioms StableMarriageF6Order.execution_totalAntichains_le_48
LEAN
lake env lean /tmp/f6_solution_axioms.lean
