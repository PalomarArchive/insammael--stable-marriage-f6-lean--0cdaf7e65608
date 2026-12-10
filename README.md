# Order-six stable marriage — Lean 4 development (Palomar submission form, v02)

Lean 4 development accompanying the manuscript *The Maximum Number of Stable Matchings for Six Men and Six Women Is 48*
(preprint, Zenodo version v10; source SHA-256 `687240613dce58f243cb8c6f06a79bec96b04c3bde498e138cb7fa6c475dd14b`).

* Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json`).
* Every `.lean` file uses the Lean module system.

## What is proved

`Challenge.lean` states, and `Solution.lean` proves, two independent theorems (`comparator.json`):

1. **`StableMarriageF6Order.exists_profile_with_48_stable_matchings` — unconditional.** A strict complete preference
   profile with six men and six women has at least 48 stable matchings (instance `DS_3`, Benjamin–Converse–Krieger 1995),
   so `f(6) ≥ 48`. Proved by kernel `decide` (no `native_decide`).
2. **`StableMarriageF6Order.execution_totalAntichains_le_48` — conditional.** For a finite poset `R` of "rotations" with male
   supports `supp : R → Finset M`, `|M| ≤ 6`, shared-man comparability `HSHARE` and the convex-execution hypothesis
   `HEXEC : ConvexExecution supp` (paper Lemma 2.1 with the token model of Lemma 2.2), the number of antichains is at most 48.

**Not formalized:** the correspondence "stable matchings = antichains of the rotation poset" (Irving–Leather), `HSHARE` for actual
rotations, `HEXEC` for actual rotations, uniqueness of the extremal poset (Prop 4.10) and the equality conditions (Cor 5.2, 5.3).
Hence `f(6) = 48` is **not** stated end to end. See `CLAIM_MAP.md` (theorem-by-theorem table, definition correspondence, gaps).

## Layout

```
lean-toolchain, lakefile.toml, lake-manifest.json
Challenge.lean, Solution.lean, comparator.json, formalization.yaml, LICENSE (Apache-2.0)
Lean/StableMarriageF6/   six modules from the earlier public release (module-converted; see PORT_DIFF.md)
Lean/F6Package/          Compose, Execution, General, Layered, Forbidden, LowerBoundDS3
Lean/Audit/ReviewerCheck.lean   #check and #print axioms of every audited declaration
AUDIT_TARGETS.json, CLAIM_MAP.md, PORT_DIFF.md, SHA256SUMS.txt, VERIFY.sh
scripts/                 generation and check helpers (not part of the proof): gen_ds3_matchings.py, gen_lowerbound_lean.py, to_module.py, static_check.py, palomar_precheck.sh
auxiliary/check_equality_case.py   COMPUTATIONAL_CHECK for the equality case (paper Supplement S10)
auxiliary/check_ds3_hypotheses.py  COMPUTATIONAL_CHECK: the DS_3 rotation poset satisfies H6, HSHARE, HEXEC and has 48 antichains
verification/            build and axiom records, statement comparison with the earlier Lean 4.27.0 build, local precheck output, independent AI review of the Challenge
```

## Build

```bash
lake exe cache get
lake build                                  # StableMarriageF6, F6Package, Challenge, Solution
lake lean Lean/Audit/ReviewerCheck.lean     # statements and axioms of audited declarations
scripts/palomar_precheck.sh                 # local checks (not the official Palomar verifier)
```

Build outside a synced (Dropbox) folder. Expected axioms for every audited declaration and both Solution theorems:
`propext`, `Classical.choice`, `Quot.sound`. `Challenge.lean` contains the only two `sorry` (the statements to be proved).
