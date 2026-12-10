# f(6) = 48 — Lean 4 development (Palomar submission form, v03)

Lean 4 development accompanying the manuscript *The Maximum Number of Stable Matchings for Six Men and Six Women Is 48*
(preprint, Zenodo version v10, DOI 10.5281/zenodo.24465529).

* Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json`).
* Every `.lean` file uses the Lean module system.

## What is proved

`Challenge.lean` states, and `Solution.lean` proves, one theorem (`comparator.json`):

```lean
theorem StableMarriageF6Order.max_stable_matchings_six :
    IsGreatest {k : ℕ | ∃ P : Profile 6, P.stableMatchings.card = k} 48
```

that is `f(6) = 48`: among all strict complete preference profiles with six men and six women the greatest number of
stable matchings is 48. `Profile`, `Profile.Stable`, `Profile.stableMatchings` are defined in `Challenge.lean`.

Proof route (all in `Lean/F6Package/Matching/`):

1. `Decomposition`: for stable matchings `μ, ν` the men-better and men-worse combinations are again stable matchings.
2. `Lattice`: the stable matchings form a finite distributive lattice (ordered by the men's ranks).
3. `Birkhoff`: the number of elements of a finite distributive lattice equals the number of antichains of its
   join-irreducible elements (Birkhoff's representation theorem from Mathlib).
4. `Irreducible`: lower covers, male supports (at least two men), the minimality lemma, and comparability of
   join-irreducibles with a common man in their supports.
5. `Execution`: every order-convex set of join-irreducibles is executed as a token run with strictly worsening ranks.
6. `Main`: with the finite-poset theorem `F6Package.execution_totalAntichains_le_48` (support-geometry bound, from the
   manuscript's Theorem 4.8 and Sections 2–3) this gives `card ≤ 48`; the lower bound is the instance `DS_3` of
   Benjamin, Converse and Krieger (`F6Package/LowerBoundDS3.lean`, kernel `decide`, no `native_decide`).

## Layout

```
lean-toolchain, lakefile.toml, lake-manifest.json
Challenge.lean, Solution.lean, comparator.json, formalization.yaml, LICENSE (Apache-2.0)
Lean/StableMarriageF6/   six modules from the earlier public release (module-converted; see PORT_DIFF.md)
Lean/F6Package/          Compose, Execution, General, Layered, Forbidden, LowerBoundDS3
Lean/F6Package/Matching/ Statement, Decomposition, Lattice, Birkhoff, Irreducible, Execution, Main
Lean/Audit/ReviewerCheck.lean   #print axioms of every audited declaration
AUDIT_TARGETS.json, CLAIM_MAP.md, PORT_DIFF.md, SHA256SUMS.txt, VERIFY.sh
scripts/                 generation and check helpers (not part of the proof)
auxiliary/               computational checks (not part of the proof)
verification/            build and axiom records, local precheck output
```

## Build

```
lake exe cache get && lake build
lake lean Lean/Audit/ReviewerCheck.lean     # axioms of audited declarations
scripts/palomar_precheck.sh                 # local checks (not the official Palomar verifier)
```

`#print axioms` of every audited declaration, including the Challenge theorem as proved in `Solution.lean`, lists only
`propext`, `Classical.choice`, `Quot.sound`.
