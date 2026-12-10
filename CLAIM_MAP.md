# Claim map — f(6) = 48 (Lean package v03)

Paper: *The Maximum Number of Stable Matchings for Six Men and Six Women Is 48* (preprint, Zenodo version v10,
DOI 10.5281/zenodo.24465529). Theorem numbers below are those of that manuscript.

| Manuscript | Lean | Status |
|---|---|---|
| Main theorem `f(6) = 48` | `StableMarriageF6Order.max_stable_matchings_six` (Challenge/Solution) | proved |
| Supplement S8: `DS_3` has 48 stable matchings | `F6Package.LowerBound.ds3_raw` (kernel `decide`) | proved |
| Theorem 4.8 (fifteen-element bound, `≤ 48` antichains) | `F6ConvexWindow.totalAntichains_le_48` | proved |
| Theorem 3.2, Corollaries 2.4–2.5, Proposition 3.1 (`N = 6`) | `F6Package.execution_totalAntichains_le_48` (hypotheses `HSHARE`, `HEXEC`) | proved; the hypotheses are discharged below |
| bridge: stable matchings ↔ antichains | `F6Package.Matching.card_eq_totalAntichains_supIrred` with the lattice structure `F6Package.Matching.SM` (Birkhoff representation; the manuscript uses the rotation poset instead) | proved |
| Lemma 2.1 + token model of Lemma 2.2 (`HEXEC`) | `F6Package.Matching.convexExecution` | proved for the join-irreducible stable matchings |
| shared-agent comparability (`HSHARE`) | `F6Package.Matching.comparable_of_common` | proved |
| minimal support size 2 (`HMIN`) | `F6Package.Matching.two_le_card_supp` | proved |

Not formalized: uniqueness of the extremal poset and the equality conditions of the manuscript (not needed for the
statement).

Definitions: `Profile`, `Profile.Stable`, `Profile.stableMatchings` in `Challenge.lean`. `Solution.lean` restates them
verbatim and transports them to the package copy `F6Package.Matching.Profile` (`Lean/F6Package/Matching/Statement.lean`).
`#print axioms` ⊆ {`propext`, `Classical.choice`, `Quot.sound`} (see `Lean/Audit/ReviewerCheck.lean` and `verification/`).
