#!/bin/bash
# Local Palomar precheck (not the official verifier). usage: scripts/palomar_precheck.sh [repository root]  -> PASS/FAIL table
# Run it in a built copy of the repository (after `lake exe cache get && lake build`), outside any synced folder.
export PATH=$HOME/.elan/bin:$PATH
P=${1:-"$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"}
B=$P
r(){ printf '%-6s %s\n' "$1" "$2"; }
cd "$P" || exit 9
bad=$(find . -name '*.lean' -not -path './.lake/*' -not -path './.git/*' | while read f; do l=$(wc -l <"$f"); h=$(head -c 200 "$f" | grep -v '^--' | grep -v '^$' | head -1); [ "$h" != "module" ] && echo "NOMODULE $f"; [ "$l" -gt 10000 ] && echo "TOOLONG $f"; done)
[ -z "$bad" ] && r PASS "1 every .lean starts with module and has <=10000 lines ($(find . -name '*.lean' -not -path './.lake/*' | wc -l) files)" || r FAIL "1 $bad"
L=$(wc -l <Challenge.lean); S=$(wc -c <Challenge.lean)
{ [ $L -le 1000 ] && [ $S -le 102400 ]; } && r PASS "2 Challenge $L lines, $S bytes (limit 1000/100KiB)$([ $L -gt 300 -o $S -gt 32768 ] && echo ' [warning >300 lines or >32KiB]')" || r FAIL "2 Challenge too large ($L lines $S bytes)"
imps=$(grep -E '^(public )?import ' Challenge.lean | sed 's/public //' | sort -u | tr '\n' ' ')
[ "$imps" = "import Mathlib " ] && r PASS "3 Challenge imports: $imps" || r FAIL "3 Challenge imports: $imps"
n=$(grep -rEn 'native_decide|decide \+native|\badmit\b|unsafe|implemented_by|\baxiom\b' --include='*.lean' Lean Solution.lean Challenge.lean | grep -v '^[^:]*:[0-9]*:\s*--' | grep -v '/-' | wc -l | tr -d ' ')
sc=$(grep -c 'sorry' Challenge.lean); so=$(grep -rn 'sorry' --include='*.lean' Lean Solution.lean | wc -l | tr -d ' ')
{ [ "$n" = 0 ] && [ "$so" = 0 ] && [ "$sc" = 2 ]; } && r PASS "4 forbidden tokens: 0; sorry only in Challenge (count $sc, the two theorems)" || r FAIL "4 forbidden=$n sorry_outside=$so sorry_in_challenge=$sc"
cd "$B" && ax=$(lake env lean <(printf 'import Solution\n#print axioms StableMarriageF6Order.exists_profile_with_48_stable_matchings\n#print axioms StableMarriageF6Order.execution_totalAntichains_le_48\n') 2>&1); cd "$P"
echo "$ax" | tr -d '\n' | tr -s ' ' | grep -q 'propext, *Classical.choice, *Quot.sound\].*propext, *Classical.choice, *Quot.sound\]' && ! echo "$ax" | grep -qE 'sorryAx|ofReduceBool' && r PASS "5 Solution axioms = {propext, Classical.choice, Quot.sound}" || r FAIL "5 axioms: $ax"
mt=$(cd $B/.lake/packages/mathlib && cat lean-toolchain); pt=$(cat lean-toolchain)
[ "$mt" = "$pt" ] && r PASS "6 lean-toolchain '$pt' == Mathlib's ($(cd $B/.lake/packages/mathlib && git rev-parse --short HEAD))" || r FAIL "6 toolchain $pt vs mathlib $mt"
python3 - <<'PY' && r PASS "7 comparator.json keys/definition_names" || r FAIL "7 comparator.json"
import json
c=json.load(open('comparator.json'))
assert set(c)<= {'challenge_module','solution_module','theorem_names','permitted_axioms','definition_names','enable_nanoda'}
assert c['definition_names']==[] and c['theorem_names'] and set(c['permitted_axioms'])<= {'propext','Quot.sound','Classical.choice'}
PY
{ [ -f lake-manifest.json ] && [ -f LICENSE ] && grep -q 'Apache License' LICENSE; } && r PASS "8 lake-manifest.json and Apache-2.0 LICENSE present" || r FAIL "8 manifest/LICENSE"
cd "$B" && out=$(lake comparator --config "$P/comparator.json" 2>&1 | head -3 | tr '\n' ' '); if echo "$out" | grep -q bwrap; then r NOT_RUN "9 lake comparator: $out"; else r INFO "9 lake comparator output: $out"; fi
