module

public import F6Package.Matching.Decomposition

@[expose] public section

/-!
Stage 2, N2 (blueprint lemmas B, C): the stable matchings of a profile form a finite
distributive lattice, ordered by the men's ranks of their partners.
-/

noncomputable section

namespace F6Package.Matching

variable {n : ℕ}

/-- The type of stable matchings of `P`. -/
abbrev SM (P : Profile n) : Type := {μ : Equiv.Perm (Fin n) // P.Stable μ}

variable (P : Profile n)

/-- The men's rank vector of a stable matching. -/
def rk (μ : SM P) : Fin n → ℕ := fun m => (P.menRank m (μ.1 m) : ℕ)

theorem rk_injective : Function.Injective (rk P) := by
  intro μ ν h
  apply Subtype.ext
  ext m
  have := congrFun h m
  simp only [rk] at this
  exact congrArg Fin.val (by
    apply (P.menRank m).injective
    exact Fin.ext this)

instance : LE (SM P) := ⟨fun a b => rk P a ≤ rk P b⟩
instance : LT (SM P) := ⟨fun a b => rk P a < rk P b⟩

instance : Max (SM P) :=
  ⟨fun a b => ⟨Classical.choose (exists_sup_stable a.2 b.2),
    (Classical.choose_spec (exists_sup_stable a.2 b.2)).1⟩⟩

instance : Min (SM P) :=
  ⟨fun a b => ⟨Classical.choose (exists_inf_stable a.2 b.2),
    (Classical.choose_spec (exists_inf_stable a.2 b.2)).1⟩⟩

theorem rk_sup (a b : SM P) : rk P (a ⊔ b) = rk P a ⊔ rk P b := by
  funext m
  have := (Classical.choose_spec (exists_sup_stable a.2 b.2)).2 m
  show ((P.menRank m (Classical.choose (exists_sup_stable a.2 b.2) m) : Fin n) : ℕ) = _
  rw [this]
  simp [rk]

theorem rk_inf (a b : SM P) : rk P (a ⊓ b) = rk P a ⊓ rk P b := by
  funext m
  have := (Classical.choose_spec (exists_inf_stable a.2 b.2)).2 m
  show ((P.menRank m (Classical.choose (exists_inf_stable a.2 b.2) m) : Fin n) : ℕ) = _
  rw [this]
  simp [rk]

instance : DistribLattice (SM P) :=
  Function.Injective.distribLattice (rk P) (rk_injective P) Iff.rfl Iff.rfl (rk_sup P) (rk_inf P)

theorem le_iff_rk {a b : SM P} : a ≤ b ↔ ∀ m, rk P a m ≤ rk P b m := Iff.rfl

theorem lt_iff_rk {a b : SM P} : a < b ↔ rk P a < rk P b := Iff.rfl

theorem rk_sup' (a b : SM P) (m : Fin n) : rk P (a ⊔ b) m = max (rk P a m) (rk P b m) :=
  congrFun (rk_sup P a b) m

theorem rk_inf' (a b : SM P) (m : Fin n) : rk P (a ⊓ b) m = min (rk P a m) (rk P b m) :=
  congrFun (rk_inf P a b) m

instance : Finite (SM P) := inferInstance

noncomputable instance : Fintype (SM P) := Fintype.ofFinite _

/-- The number of stable matchings is the cardinality of the type `SM P`. -/
theorem card_stableMatchings_eq : P.stableMatchings.card = Fintype.card (SM P) := by
  classical
  unfold Profile.stableMatchings
  rw [Fintype.card_subtype]

end F6Package.Matching
