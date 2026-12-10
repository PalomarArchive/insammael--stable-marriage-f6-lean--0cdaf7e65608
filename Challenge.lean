module

public import Mathlib

/-!
# Stable marriage: the order-six lower bound and the poset bound behind `f(6) ≤ 48`

This file states two independent results about the maximum number `f(n)` of stable matchings of a
strict complete preference profile with `n` men and `n` women.

* **`exists_profile_with_48_stable_matchings` (unconditional).** Some profile with six men and six
  women has at least `48` stable matchings, so `f(6) ≥ 48`. The instance is `DS_3` of Benjamin,
  Converse and Krieger (paper, Supplementary S8). Stability is the usual one: no man and woman who
  both strictly prefer each other to their partners.
* **`execution_totalAntichains_le_48` (conditional).** The poset-and-token part of the upper bound
  `f(6) ≤ 48`. For a finite poset `R` of "rotations" with male supports `supp`, at most six men,
  the sharing hypothesis `HSHARE` (rotations whose male supports intersect are comparable) and the
  execution hypothesis `HEXEC` (every order-convex set of rotations can be executed as a token run
  with strictly worsening ranks), the poset has at most `48` antichains. This is the formal core of
  the paper's Corollaries 2.4–2.5, Proposition 3.1 (the case `N = 6`), Theorem 3.2 and Theorem 4.8
  for an abstract support map; `HEXEC` abstracts Lemma 2.1 together with the first part of the
  proof of Lemma 2.2 (the convex window is executed as a token run), and is proved in the paper,
  not here, for the rotations of an actual instance.

The conditional theorem takes `HSHARE` and `HEXEC` as hypotheses. `HSHARE` is the male-support
case of the shared-agent comparability of rotations that the paper cites as Claim 4.6 of
Karlin–Oveis Gharan–Weber (STOC 2018), and `HEXEC` is Lemma 2.1 of the paper together with the
token modelling of its Lemma 2.2. The correspondence "stable matchings of a profile =
antichains (down-sets) of its rotation poset" (Irving–Leather) is **not** formalised here, so this
file does **not** state `f(6) = 48` end to end.
-/

@[expose] public section
noncomputable section

namespace StableMarriageF6Order

section LowerBound

/-- A strict complete preference profile with `n` men and `n` women, both indexed by `Fin n`.
`menRank m w` is the position of woman `w` in man `m`'s list and `womenRank w m` is the position
of man `m` in woman `w`'s list; position `0` is the first choice. Each list is a bijection, so
preferences are strict and complete. -/
structure Profile (n : ℕ) where
  menRank : Fin n → Fin n ≃ Fin n
  womenRank : Fin n → Fin n ≃ Fin n

/-- A perfect matching `μ` pairs man `m` with woman `μ m`. It is stable if there is no man `m`
and woman `w` who both strictly prefer each other to their partners in `μ`. -/
def Profile.Stable {n : ℕ} (P : Profile n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n,
    ¬ (P.menRank m w < P.menRank m (μ m) ∧ P.womenRank w m < P.womenRank w (μ.symm w))

/-- The finite set of stable matchings of `P`. -/
def Profile.stableMatchings {n : ℕ} (P : Profile n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter P.Stable

/-- Lower bound for `f(6)`: some profile with six men and six women has at least `48` stable
matchings. The proof uses the instance `DS_3` of Benjamin, Converse and Krieger (paper,
Supplementary S8); the statement itself is only existential. -/
theorem exists_profile_with_48_stable_matchings :
    ∃ P : Profile 6, 48 ≤ P.stableMatchings.card := by
  sorry

end LowerBound

section UpperBound

open Finset
attribute [local instance] Classical.propDecidable

/-- Every two comparable members of `s` are equal (the empty set and singletons are antichains).
This is equivalent to `IsAntichain (· ≤ ·)` on the underlying set of `s`. -/
def antichain {V : Type*} [PartialOrder V] (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → x = y

/-- The finite family of all antichains (the empty antichain included). -/
def antichains (V : Type*) [Fintype V] [PartialOrder V] : Finset (Finset V) :=
  Finset.univ.filter (fun s => antichain s)

/-- The total number of antichains. -/
def totalNumberOfAntichains (V : Type*) [Fintype V] [PartialOrder V] : ℕ := (antichains V).card

/-- The men appearing in the supports indexed by `Q`. -/
def supportUnion {R M : Type*} (supp : R → Finset M) (Q : Finset R) : Finset M :=
  Q.biUnion supp

/-- Order-convexity of a finite set. -/
def OrderConvex {R : Type*} [PartialOrder R] (Q : Finset R) : Prop :=
  ∀ x ∈ Q, ∀ z ∈ Q, ∀ y, x ≤ y → y ≤ z → y ∈ Q

/-- Token run: `q` steps; the support of each step has at least two members, non-participants keep
their token, participants strictly worsen their token (rank). Each `state i` is a bijection from
the participants `B` to the tokens `W`. -/
structure TokenRun (B W : Type*) [Fintype B] [Fintype W] (q : ℕ) where
  /-- The participants of step `i`. -/
  support : Fin q → Finset B
  /-- The token assignment before step `i` (`i.castSucc`) and after it (`i.succ`). -/
  state : Fin (q + 1) → (B ≃ W)
  /-- The rank of a token for a participant; larger is worse. -/
  rank : B → W → ℕ
  /-- Every step has at least two participants. -/
  HMIN : ∀ i, 2 ≤ (support i).card
  /-- Non-participants of step `i` keep their token. -/
  HOUT : ∀ i b, b ∉ support i → state i.castSucc b = state i.succ b
  /-- Participants of step `i` strictly worsen the rank of their token. -/
  HWORSE : ∀ i b, b ∈ support i →
    rank b (state i.castSucc b) < rank b (state i.succ b)

/-- Every order-convex set `Q` of rotations is executed as a token run on the men
`supportUnion supp Q`: `e` lists the rotations of `Q` in some order (the order is *not* required
to be a linear extension, which only weakens the hypothesis), and step `i` is a rotation with male
support `supp (e i)`. The ranks `rank` are arbitrary natural numbers chosen per run (only strict
worsening along the run is required), and the token set is identified with the participant set.
Applying this to singletons forces `2 ≤ (supp ρ).card` for every `ρ`. -/
def ConvexExecution {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M) : Prop :=
  ∀ Q : Finset R, OrderConvex Q →
    ∃ (e : Fin Q.card ≃ Q)
      (T : TokenRun (supportUnion supp Q) (supportUnion supp Q) Q.card),
      ∀ i : Fin Q.card,
        (T.support i).map (Function.Embedding.subtype (· ∈ supportUnion supp Q))
          = supp (e i)

/-- Upper bound for the number of antichains of a finite poset `R` equipped with a male-support map
`supp` into at most six men: if rotations with intersecting supports are comparable (`HSHARE`) and
every order-convex set of rotations has a token execution (`HEXEC`), then `R` has at most `48`
antichains, the empty antichain included. This is the abstract poset-and-token part of the bound
`f(6) ≤ 48`; the passage from the rotations of an actual instance to these hypotheses, and the
correspondence between stable matchings and antichains, are not formalised. -/
theorem execution_totalAntichains_le_48
    {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M)
    (H6 : Fintype.card M ≤ 6)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty → rho ≤ sigma ∨ sigma ≤ rho)
    (HEXEC : ConvexExecution supp) :
    totalNumberOfAntichains R ≤ 48 := by
  sorry

end UpperBound

end StableMarriageF6Order
