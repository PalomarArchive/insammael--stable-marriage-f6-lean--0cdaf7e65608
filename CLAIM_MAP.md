# Claim map — f(6) = 48 (order-six stable marriage), Lean package v02 (Palomar submission form)

Paper: *The Maximum Number of Stable Matchings for Six Men and Six Women Is 48* (preprint, Zenodo version v10,
source SHA-256 `687240613dce58f243cb8c6f06a79bec96b04c3bde498e138cb7fa6c475dd14b`).
Theorem numbers below are those of that manuscript.

## Paper / research claim

Thm 5.1: the maximum number of stable matchings of a strict complete order-six instance is `f(6) = 48`.
The upper bound reduces (rotation poset, Irving–Leather downset correspondence) to Thm 4.8:
a finite poset with `|P| ≤ 15`, width ≤ 3 and property CI2 has at most 48 antichains (empty antichain included).

## Lean targets (roles as in `AUDIT_TARGETS.json`)

HEADLINE: `F6Package.Execution:F6Package.execution_totalAntichains_le_48`
BRIDGE:   `StableMarriageF6.F6RotationSupportCI2:F6RotationSupport.widthLE3_and_ci2_of_rotation_support`,
          `F6Package.Execution:F6Package.{hmin,hcap2,hcap3}_of_execution`, `F6Package.Execution:F6Package.card_le_15_of_execution`,
          `F6Package.Compose:F6Package.support_totalAntichains_le_48`,
          `F6SmallBlockTokenCapacity.TokenRun.{SMALL_BLOCK_TOKEN_CAPACITIES,SIX_SITE_INCIDENCE_OPTIONAL}`
CORE:     `StableMarriageF6.F6ConvexWindowN15:F6ConvexWindow.totalAntichains_le_48`, `F6Package.General:F6Package.{linear_growth,width_two_bound}`,
          `F6ConvexWindowFull.T1`–`T4`, `F6ConvexWindow.totalAntichains_le_46_of_six_triples`
COROLLARY: `F6Package.Layered:F6Package.layered_*`, `F6Package.Forbidden:F6Package.ci2_iff_forbidden`, `F6Package.General:F6Package.commonInc_*`

### Statement of the headline target

```lean
theorem F6Package.execution_totalAntichains_le_48
    {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M)
    (H6 : Fintype.card M ≤ 6)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty → rho ≤ sigma ∨ sigma ≤ rho)
    (HEXEC : ConvexExecution supp) :
    F6ConvexWindow.totalAntichains (V := R) ≤ 48
```

`R` = rotations (abstract finite poset), `M` = men, `supp ρ` = men participating in ρ.
`ConvexExecution supp` (defined in `Lean/F6Package/Execution.lean`) says: every order-convex `Q ⊆ R` is listed by an
equivalence `e : Fin |Q| ≃ Q` and executed as a token run on the men `B(Q) = supportUnion supp Q`
whose step-`i` support is `supp (e i)`.

**Coverage status — fully represented in one terminal Lean theorem: NO.**
The headline is the poset/token part of the proof of Thm 5.1. Three inputs stay outside Lean (see "Known formalization gaps").

## Theorem-by-theorem correspondence

| Paper | Statement (short) | Lean declaration(s) | Level |
|---|---|---|---|
| Lemma 2.1 | convex rotation windows can be eliminated consecutively | hypothesis `F6Package.ConvexExecution` (together with the token model of Lemma 2.2) | paper only; Lean takes it as hypothesis HEXEC |
| Lemma 2.2 | `2|Q| ≤ b(b−1)`; `b ≤ 2 ⇒ |Q| ≤ 1`; `b ≤ 3 ⇒ |Q| ≤ 2` | `TokenRun.participation_count`, `TokenRun.incidence_bounds`, `TokenRun.TWO_SITE_CAPACITY`, `TokenRun.THREE_SITE_CAPACITY`, `TokenRun.SMALL_BLOCK_TOKEN_CAPACITIES`; linked to convex `Q` by `hcap2_of_execution`, `hcap3_of_execution` | Lean (abstract token model) + HEXEC |
| Cor 2.4 | at most 15 rotations | `TokenRun.SIX_SITE_INCIDENCE_OPTIONAL`, `card_le_15_of_execution` | Lean under HEXEC |
| Cor 2.5 | width ≤ 3 | `F6RotationSupport.widthLE3_of_rotation_support` | Lean (abstract support geometry; HMIN, HSHARE) |
| Prop 3.1 | `|B(Z)| ≤ N−3`, `width(Z) ≤ ⌊(N−3)/2⌋`, `|Z| ≤ C(N−3,2)` | `commonInc_support_budget`, `commonInc_antichain_budget` (`2|s|+3 ≤ N` for every antichain `s ⊆ Z`, i.e. width ≤ ⌊(N−3)/2⌋), `commonInc_card_budget` | Lean (general N; the last under HEXEC) |
| Thm 3.2 | `Z(α,β)` is a chain of size ≤ 2 (N = 6) | `F6RotationSupport.ci2_of_rotation_support`, `widthLE3_and_ci2_of_rotation_support` | Lean (abstract; HCAP2, HCAP3 explicit, discharged from HEXEC by `hcap2/3_of_execution`) |
| Def 3.3 | CI2 | `F6ConvexWindow.CI2` | definition (see correspondence table) |
| Prop 3.4 | CI2 ⇔ no induced 2+1+1, 2+3 | `F6Package.ci2_iff_forbidden` (`HasInduced211`, `HasInduced23`) | Lean |
| Lemma 4.1 | `A₃ ≤ ⌊(n−1)/2⌋` | `F6ConvexWindowFull.T1` (`2·A₃+1 ≤ n`) | Lean |
| Lemma 4.2 | `A₂ ≤ 2n−3` | `F6ConvexWindowFull.T2` (`A₂+3 ≤ 2n`) | Lean |
| Cor 4.3 | `|𝒜(P)| ≤ 3n−2+⌊(n−1)/2⌋` | `F6Package.linear_growth` (general n; hypotheses `WidthLE 3`, `CI2`, `0 < Ak 3`); `F6ConvexWindowFull.T3` (n ≤ 14, ≤ 46) | Lean |
| Lemma 4.5 | n = 15, `A₃ ≥ 6` ⇒ ≤ 46 | `F6ConvexWindow.totalAntichains_le_46_of_six_triples` (Lean name `m` for the paper's `r` in `n15_large_triple_arithmetic` etc.) | Lean |
| Lemma 4.6 | width ≤ 2, `n ≥ 2` ⇒ `|𝒜(P)| ≤ 2n+⌊n/2⌋−1` | `F6Package.width_two_bound` (general n); `F6ConvexWindowFull.T4` (n ≤ 15, ≤ 36) | Lean |
| Thm 4.8 | `|P| ≤ 15`, width ≤ 3, CI2 ⇒ ≤ 48 | `F6ConvexWindow.totalAntichains_le_48` (Palomar PALOMAR-2026-09-20-000010 v1) | Lean |
| Prop 4.9 | `P_* = P_5` has 48 antichains | `F6Package.layered_widthLE3`, `layered_A3_pos`, `layered_CI2`, `layered_totalAntichains` (`|𝒜(P_L)|+2 = 10L`, `L ≥ 1`), `layered_five_totalAntichains` | Lean (kernel proof for general L; no `native_decide`) |
| Prop 4.10 | uniqueness at equality | — | paper only (not formalized) |
| Thm 5.1 | `f(6) = 48` | upper bound: `execution_totalAntichains_le_48` is the poset/token part; lower bound: `exists_profile_with_48_stable_matchings` | paper (connection of stable matchings to antichains); the two Lean statements are not combined into `f(6) = 48`; see gaps |
| Supplement S8 | `DS₃` has 48 stable matchings (lower bound `f(6) ≥ 48`) | `F6Package.LowerBound.ds3_raw` (raw form) and `StableMarriageF6Order.exists_profile_with_48_stable_matchings` (Challenge theorem 1; `Profile`, `Profile.Stable`, `Profile.stableMatchings`) | Lean, kernel `decide` (no `native_decide`, no `Lean.ofReduceBool`); matrix `R` of S8 as 0-based ranks (men `R_ij−1`, women `6−R_ij`); the table of 48 matchings is generated by `scripts/gen_ds3_matchings.py` and checked by the kernel |
| Cor 5.2, 5.3, Rem 5.4 | equality case, lattice uniqueness, join-irreducible computation for `DS₃` | — | paper only; Rem 5.4 has the COMPUTATIONAL_CHECK `auxiliary/check_equality_case.py` |

Verdict vocabulary: `LEAN_VERIFIED` here means: compiles with Lean v4.36.0 / Mathlib v4.36.0 (all files `module`), no `sorry`, no new axiom,
`#print axioms` ⊆ {`propext`, `Classical.choice`, `Quot.sound`} (see `Lean/Audit/ReviewerCheck.lean` and `verification/`),
and the statement is the one above. Independent clean-room verification is the Auditor's job.

## Definition correspondence (paper ↔ Lean)

| Paper | Lean | Same meaning? / evidence |
|---|---|---|
| `x ∥ z` (incomparable) and `Inc(x) = {z : z ∥ x}` | `F6ConvexWindow.IncRel x z := ¬ x ≤ z ∧ ¬ z ≤ x`; `Inc x := univ.filter (IncRel x)` | Same. `IncRel x x` is false, so `x ∉ Inc x`, as for `z ∥ x`. |
| 𝒜(P): set of antichains **including the empty one** | `F6ConvexWindow.antichains := univ.filter Antichain`; `totalAntichains := antichains.card` | Same. `Antichain s := ∀ x∈s, ∀ y∈s, x ≤ y → x = y` accepts `∅` and singletons (`Ak_zero : Ak 0 = 1`, `Ak_one : Ak 1 = card V`). `antichain_iff_dilworth` ties it to the pairwise-incomparable form used in `DilworthTheorem`. |
| `A_j` = number of j-element antichains | `Ak j := ((antichains).filter (·.card = j)).card` | Same. |
| width(P) ≤ k | `WidthLE k := ∀ s, Antichain s → s.card ≤ k` | Same (width = largest antichain size). `w3_antichain_card_le`: `WidthLE 3` is the hypothesis W3 of the Dilworth file. |
| CI2 (Def 3.3): for `x<y`, `Inc(x)∩Inc(y)` is a chain of cardinality ≤ 2 | `F6ConvexWindow.CI2 := ∀ x y, x < y → Chain (Inc x ∩ Inc y) ∧ (Inc x ∩ Inc y).card ≤ 2` with `Chain s := ∀ x∈s, ∀ y∈s, x ≤ y ∨ y ≤ x` | Same. |
| order-convex `Q` (not defined in the text; used as: `z₁ ≤ y ≤ z₂`, `z₁,z₂∈Z` ⇒ `y∈Z`, proof of Prop 3.1) | `F6RotationSupport.OrderConvex Q := ∀ x∈Q, ∀ z∈Q, ∀ y, x ≤ y → y ≤ z → y ∈ Q` | Same as the usage in the paper; the manuscript gives no separate definition (standard one assumed). Empty and singleton sets are convex. |
| `supp(ρ)`, `B(Q) = ⋃_{ρ∈Q} supp(ρ)` | `supp : R → Finset M` (abstract); `F6RotationSupport.supportUnion supp Q := Q.biUnion supp` | Same, abstracted: `R` is an arbitrary finite poset, not the actual rotation poset of an instance (gap, below). |
| `Z = Inc(α) ∩ Inc(β)` | `F6RotationSupport.commonInc α β := Inc α ∩ Inc β` | Same. |
| `[α,β]` (interval) | `F6RotationSupport.interval α β := univ.filter (α ≤ · ∧ · ≤ β)` | Same. |
| token model of Lemma 2.2 | `F6SmallBlockTokenCapacity.TokenRun B W q` (`support`, `state : Fin (q+1) → B ≃ W`, `rank`, `HMIN` (≥ 2 participants), `HOUT` (non-participants keep their token), `HWORSE` (participants strictly worsen)) | Modelling of the paper's elimination sequence; in `ConvexExecution` the token pool is named by the men's initial partners, so `W := B(Q)` (capacity theorems only use `Fintype.card B`). Faithfulness of this model to actual rotations is a paper argument (gap HEXEC). |
| `P_*`, `P_L` | `F6Package.Layered L := Fin L × Fin 3` with `(i,a) < (j,b) ⇔ i+2 ≤ j ∨ (i+1 = j ∧ a ≠ b)` | Same as paper Prop 4.9 with 0-based indices (`P_* = Layered 5`). |

**FIDELITY_GAP: none found** in the definitions above. Differences are noted in the right-hand column
(`OrderConvex` has no explicit paper definition; the token model is an abstraction of actual rotations).

## Known formalization gaps (outside Lean)

1. **HSHARE** — rotations that share a man are comparable (paper: Karlin–Oveis Gharan–Weber, Claim 4.6; classical rotation-poset fact). Hypothesis of every support theorem.
2. **HEXEC** (`ConvexExecution`) — Lemma 2.1 (a convex rotation set can be eliminated consecutively) and the identification of that execution with the token model (Lemma 2.2). Proved on paper only.
3. **Stable matchings ↔ downsets** — number of stable matchings = number of antichains of the rotation poset (Irving–Leather; classical). Not formalized.
4. Prop 4.10 (uniqueness at equality), Cor 5.2, Cor 5.3, Rem 5.4 — paper only.
5. Stable-marriage and rotation theory itself (the actual rotation poset of an instance) is not formalized; `R` is an abstract finite poset.

## Palomar Challenge/Solution (new in v02)

`Challenge.lean` (module `Challenge`) states two theorems in namespace `StableMarriageF6Order`:
`exists_profile_with_48_stable_matchings` (unconditional lower bound) and
`execution_totalAntichains_le_48` (the headline above, restated with self-contained definitions `antichain`,
`antichains`, `totalNumberOfAntichains`, `supportUnion`, `OrderConvex`, `TokenRun`, `ConvexExecution`).
`Solution.lean` (module `Solution`) restates the definitions verbatim (`verification/CHALLENGE_SOLUTION_DEF_DIFF.txt`) and proves
both theorems from the package. `comparator.json` lists both theorems and `definition_names = []`
(no definition is left as a hole).

## Proof source changes (v01 → v02)

Toolchain: Lean v4.27.0 → v4.36.0, Mathlib v4.27.0 → v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), every `.lean`
file converted to the module system (`module`, `public import`, `@[expose] public section`). Details and SHA-256 of every
file before/after: `PORT_DIFF.md`. Summary: five of the six frozen modules and four of the five v01 package files changed only
by the mechanical conversion; `F6ConvexWindow.lean` has the 6-line compatibility patch also used in the v08 public release;
`Layered.lean` has proof-internal repairs (auxiliary `crossL`, `crossR`, `mem_cross`; five `simp` calls replaced), with all
audited statements unchanged (26 declarations, `verification/STATEMENT_DIFF_v01_v02.txt`: identical `#check` and `#print axioms`
output). New: `Lean/F6Package/LowerBoundDS3.lean`, `Challenge.lean`, `Solution.lean`.
Trust-sensitive elements: no `sorry`/`admit`/new `axiom`/`unsafe`/`implemented_by` and no `native_decide` anywhere; the only
`sorry` are the two deliberate ones in `Challenge.lean`. Plain `decide`/`decide +kernel` is used in the frozen
`F6ConvexWindowN15.lean` (once, for `Nat.choose 3 2 = 3`) and in `LowerBoundDS3.lean`. The repository file
`lean/StableMarriageF6/Witness48.lean` of the earlier project (which uses `native_decide` and a different matrix) is not part of this package.
