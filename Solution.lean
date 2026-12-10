module

public import Mathlib
public import F6Package

/-!
# Solution for `Challenge`

The definitions are the Challenge's, copied verbatim. The proof transports them to the package copy
of the definitions and uses `F6Package.Matching.max_stable_matchings_six_pkg`.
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

theorem card_eq_pkg {n : ℕ} (P : Profile n) :
    P.stableMatchings.card =
      (F6Package.Matching.Profile.stableMatchings
        (⟨P.menRank, P.womenRank⟩ : F6Package.Matching.Profile n)).card := by
  unfold Profile.stableMatchings F6Package.Matching.Profile.stableMatchings
  congr 1

/-- `f(6) = 48`. -/
theorem max_stable_matchings_six :
    IsGreatest {k : ℕ | ∃ P : Profile 6, P.stableMatchings.card = k} 48 := by
  obtain ⟨⟨Q, hQ⟩, hub⟩ := F6Package.Matching.max_stable_matchings_six_pkg
  refine ⟨⟨⟨Q.menRank, Q.womenRank⟩, ?_⟩, ?_⟩
  · rw [card_eq_pkg]; exact hQ
  · rintro k ⟨P, rfl⟩
    exact hub ⟨⟨P.menRank, P.womenRank⟩, (card_eq_pkg P).symm⟩

end StableMarriageF6Order
