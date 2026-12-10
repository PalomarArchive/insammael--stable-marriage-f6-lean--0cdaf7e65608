module

public import Mathlib

/-!
# Stable marriage: `f(6) = 48`

For `n` men and `n` women with strict complete preferences, a perfect matching is stable if no man
and woman prefer each other to their partners. This file states that among all profiles with six men
and six women the greatest number of stable matchings is `48`.
-/

@[expose] public section
noncomputable section

namespace StableMarriageF6Order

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

/-- `f(6) = 48`: among all strict complete preference profiles with six men and six women,
the greatest number of stable matchings is `48`. -/
theorem max_stable_matchings_six :
    IsGreatest {k : ℕ | ∃ P : Profile 6, P.stableMatchings.card = k} 48 := by
  sorry

end StableMarriageF6Order
