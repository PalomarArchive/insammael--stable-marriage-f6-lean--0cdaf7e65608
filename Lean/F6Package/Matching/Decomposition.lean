module

public import F6Package.Matching.Statement

@[expose] public section

/-!
Stage 2, N1 (blueprint lemmas A, A'): the men-better and men-worse combination of two stable
matchings is again a stable matching.  The men-better combination `lamFun` is shown injective
by a local case analysis; the men-worse one is obtained from it by exchanging the roles of men
and women (so the counting lemma A is not needed).
-/

noncomputable section

namespace F6Package.Matching

variable {n : ℕ} {P : Profile n}

/-- The profile with the roles of men and women exchanged. -/
def Profile.swap (P : Profile n) : Profile n := ⟨P.womenRank, P.menRank⟩

theorem Profile.stable_swap_iff {μ : Equiv.Perm (Fin n)} :
    P.swap.Stable μ.symm ↔ P.Stable μ := by
  unfold Profile.Stable Profile.swap
  simp only [Equiv.symm_symm]
  constructor
  · intro h m w ⟨h1, h2⟩
    exact h w m ⟨h2, h1⟩
  · intro h w m ⟨h1, h2⟩
    exact h m w ⟨h2, h1⟩

/-- The better partner of `m` among `μ m` and `ν m`. -/
def lamFun (P : Profile n) (μ ν : Equiv.Perm (Fin n)) (m : Fin n) : Fin n :=
  if P.menRank m (μ m) ≤ P.menRank m (ν m) then μ m else ν m

theorem rank_lamFun (P : Profile n) (μ ν : Equiv.Perm (Fin n)) (m : Fin n) :
    P.menRank m (lamFun P μ ν m) = min (P.menRank m (μ m)) (P.menRank m (ν m)) := by
  unfold lamFun
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (not_le.mp h).le).symm

theorem lamFun_mem (P : Profile n) (μ ν : Equiv.Perm (Fin n)) (m : Fin n) :
    lamFun P μ ν m = μ m ∨ lamFun P μ ν m = ν m := by
  unfold lamFun; split_ifs <;> simp

/-- Mixed case of the injectivity of `lamFun`. -/
theorem mixed_contra {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν)
    {m₁ m₂ : Fin n} (h12 : m₁ ≠ m₂) (h : μ m₁ = ν m₂)
    (c1 : P.menRank m₁ (μ m₁) ≤ P.menRank m₁ (ν m₁))
    (c2 : P.menRank m₂ (ν m₂) < P.menRank m₂ (μ m₂)) : False := by
  rw [Profile.stable_iff] at hμ hν
  have hne : μ m₁ ≠ ν m₁ := fun he => h12 (ν.injective (he.symm.trans h))
  have c1' : P.menRank m₁ (μ m₁) < P.menRank m₁ (ν m₁) :=
    lt_of_le_of_ne c1 (fun he => hne ((P.menRank m₁).injective he))
  have h1 := hν m₁ m₂ (by rw [← h]; exact c1')
  have h2 := hμ m₂ m₁ (by rw [h]; exact c2)
  rw [← h] at h1
  exact lt_asymm h1 h2

theorem lamFun_injective {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    Function.Injective (lamFun P μ ν) := by
  intro m₁ m₂ h
  by_contra h12
  unfold lamFun at h
  by_cases c1 : P.menRank m₁ (μ m₁) ≤ P.menRank m₁ (ν m₁) <;>
    by_cases c2 : P.menRank m₂ (μ m₂) ≤ P.menRank m₂ (ν m₂) <;> simp only [c1, c2, ite_true, ite_false] at h
  · exact h12 (μ.injective h)
  · exact mixed_contra hμ hν h12 h c1 (not_le.mp c2)
  · exact mixed_contra hμ hν (Ne.symm h12) h.symm c2 (not_le.mp c1)
  · exact h12 (ν.injective h)

theorem lamFun_stable {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    ∀ m m' : Fin n, P.menRank m (lamFun P μ ν m') < P.menRank m (lamFun P μ ν m) →
      P.womenRank (lamFun P μ ν m') m' < P.womenRank (lamFun P μ ν m') m := by
  rw [Profile.stable_iff] at hμ hν
  intro m m' h
  have h1 : P.menRank m (lamFun P μ ν m) ≤ P.menRank m (μ m) := by
    rw [rank_lamFun]; exact min_le_left _ _
  have h2 : P.menRank m (lamFun P μ ν m) ≤ P.menRank m (ν m) := by
    rw [rank_lamFun]; exact min_le_right _ _
  rcases lamFun_mem P μ ν m' with e | e
  · rw [e] at h ⊢
    exact hμ m m' (lt_of_lt_of_le h h1)
  · rw [e] at h ⊢
    exact hν m m' (lt_of_lt_of_le h h2)

/-- The men-better combination of two stable matchings, as a permutation. -/
def lamPerm (P : Profile n) {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (lamFun P μ ν)
    ⟨lamFun_injective hμ hν, Finite.surjective_of_injective (lamFun_injective hμ hν)⟩

theorem lamPerm_apply {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) (m : Fin n) :
    lamPerm P hμ hν m = lamFun P μ ν m := rfl

theorem lamPerm_stable {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    P.Stable (lamPerm P hμ hν) := by
  rw [Profile.stable_iff]
  exact lamFun_stable hμ hν

/-- Existence of the men-better combination, with its rank formula. -/
theorem exists_inf_stable {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    ∃ σ : Equiv.Perm (Fin n), P.Stable σ ∧
      ∀ m, P.menRank m (σ m) = min (P.menRank m (μ m)) (P.menRank m (ν m)) :=
  ⟨lamPerm P hμ hν, lamPerm_stable hμ hν, fun m => rank_lamFun P μ ν m⟩

/-- Existence of the men-worse combination, with its rank formula. -/
theorem exists_sup_stable {μ ν : Equiv.Perm (Fin n)} (hμ : P.Stable μ) (hν : P.Stable ν) :
    ∃ ρ : Equiv.Perm (Fin n), P.Stable ρ ∧
      ∀ m, P.menRank m (ρ m) = max (P.menRank m (μ m)) (P.menRank m (ν m)) := by
  have hμ' : P.swap.Stable μ.symm := Profile.stable_swap_iff.mpr hμ
  have hν' : P.swap.Stable ν.symm := Profile.stable_swap_iff.mpr hν
  set σ := lamPerm P.swap hμ' hν' with hσ
  refine ⟨σ.symm, ?_, ?_⟩
  · rw [← Profile.stable_swap_iff]
    simpa [Equiv.symm_symm] using lamPerm_stable hμ' hν'
  · intro m
    set w := σ.symm m with hw
    have hm : σ w = m := by rw [hw]; exact Equiv.apply_symm_apply σ m
    have hσw : σ w = lamFun P.swap μ.symm ν.symm w := rfl
    rw [hσw] at hm
    unfold lamFun at hm
    simp only [Profile.swap] at hm
    rw [Profile.stable_iff] at hμ hν
    by_cases c : P.womenRank w (μ.symm w) ≤ P.womenRank w (ν.symm w)
    · simp only [c, ite_true] at hm
      have hmw : μ m = w := by rw [← hm]; exact Equiv.apply_symm_apply μ w
      have : P.menRank m (ν m) ≤ P.menRank m w := by
        by_contra hlt
        have hlt := not_le.mp hlt
        have := hν m (ν.symm w) (by rwa [Equiv.apply_symm_apply])
        rw [Equiv.apply_symm_apply, ← hm] at this
        exact absurd c (not_le.mpr this)
      rw [hmw, max_eq_left this]
    · simp only [c, ite_false] at hm
      have hmw : ν m = w := by rw [← hm]; exact Equiv.apply_symm_apply ν w
      have : P.menRank m (μ m) ≤ P.menRank m w := by
        by_contra hlt
        have hlt := not_le.mp hlt
        have := hμ m (μ.symm w) (by rwa [Equiv.apply_symm_apply])
        rw [Equiv.apply_symm_apply, ← hm] at this
        exact absurd this (not_lt.mpr (not_le.mp c).le)
      rw [← hmw, max_eq_right (by rw [hmw]; exact this)]

end F6Package.Matching
