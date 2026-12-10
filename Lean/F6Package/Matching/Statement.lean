module

public import Mathlib

@[expose] public section

/-!
Stage 2, N1: the stable-marriage setting inside the package.  The three definitions are
copies of the Challenge definitions `Profile`, `Profile.Stable`, `Profile.stableMatchings`
(same bodies); the Solution file transports the Challenge's versions to these.
-/

noncomputable section

namespace F6Package.Matching

/-- A strict complete preference profile with `n` men and `n` women. -/
structure Profile (n : ℕ) where
  menRank : Fin n → Fin n ≃ Fin n
  womenRank : Fin n → Fin n ≃ Fin n

/-- A perfect matching `μ` is stable if there is no blocking pair. -/
def Profile.Stable {n : ℕ} (P : Profile n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n,
    ¬ (P.menRank m w < P.menRank m (μ m) ∧ P.womenRank w m < P.womenRank w (μ.symm w))

/-- The finite set of stable matchings of `P`. -/
def Profile.stableMatchings {n : ℕ} (P : Profile n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter P.Stable

variable {n : ℕ} (P : Profile n)

/-- Stability stated with the matched woman `μ m'` in place of `w`. -/
theorem Profile.stable_iff {μ : Equiv.Perm (Fin n)} :
    P.Stable μ ↔ ∀ m m' : Fin n,
      P.menRank m (μ m') < P.menRank m (μ m) → P.womenRank (μ m') m' < P.womenRank (μ m') m := by
  constructor
  · intro h m m' h1
    by_contra h2
    refine h m (μ m') ⟨h1, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact lt_of_le_of_ne (not_lt.mp h2) (fun he => by
      have := (P.womenRank (μ m')).injective he
      subst this
      exact lt_irrefl _ h1)
  · intro h m w hb
    have := h m (μ.symm w) (by simpa using hb.1)
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hb.2 (not_lt.mpr this.le)

end F6Package.Matching
