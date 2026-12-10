module

public import F6Package.Matching.Lattice

@[expose] public section

/-!
Stage 2, N3 (blueprint lemmas E–I): join-irreducible stable matchings, their lower covers and
male supports, the minimality lemma G, the sharing property H, and the supremum of a down-set.
-/

noncomputable section

namespace F6Package.Matching

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} (P : Profile n) [OrderBot (SM P)]

attribute [local instance] Classical.propDecidable

/-- The join of all stable matchings strictly below `j` (the lower cover of a join-irreducible). -/
def lowerCover (j : SM P) : SM P := ((Finset.univ : Finset (SM P)).filter (· < j)).sup id

theorem lowerCover_le (j : SM P) : lowerCover P j ≤ j :=
  Finset.sup_le (fun _ hx => (Finset.mem_filter.mp hx).2.le)

theorem le_lowerCover {x j : SM P} (h : x < j) : x ≤ lowerCover P j :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem lowerCover_lt {j : SM P} (hj : SupIrred j) : lowerCover P j < j := by
  refine lt_of_le_of_ne (lowerCover_le P j) (fun h => ?_)
  obtain ⟨i, hi, hij⟩ := hj.finset_sup_eq h
  exact (Finset.mem_filter.mp hi).2.ne hij

theorem partner_eq_iff (x y : SM P) (m : Fin n) : x.1 m = y.1 m ↔ rk P x m = rk P y m := by
  constructor
  · intro h; simp only [rk, h]
  · intro h
    exact (P.menRank m).injective (Fin.ext h)

/-- The male support of `j`: the men whose partner changes from the lower cover to `j`. -/
def supp (j : SM P) : Finset (Fin n) :=
  Finset.univ.filter (fun m => j.1 m ≠ (lowerCover P j).1 m)

theorem mem_supp {j : SM P} {m : Fin n} : m ∈ supp P j ↔ j.1 m ≠ (lowerCover P j).1 m := by
  simp [supp]

theorem rk_lowerCover_lt {j : SM P} (_hj : SupIrred j) {m : Fin n} (hm : m ∈ supp P j) :
    rk P (lowerCover P j) m < rk P j m := by
  refine lt_of_le_of_ne (lowerCover_le P j m) (fun h => ?_)
  exact (mem_supp P).mp hm ((partner_eq_iff P _ _ m).mpr h.symm)

theorem not_mem_supp_iff {j : SM P} {m : Fin n} :
    m ∉ supp P j ↔ rk P j m = rk P (lowerCover P j) m := by
  rw [mem_supp, not_not, partner_eq_iff]

/-- F: every support has at least two men. -/
theorem two_le_card_supp {j : SM P} (hj : SupIrred j) : 2 ≤ (supp P j).card := by
  have hne : (supp P j).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : j = lowerCover P j := by
      refine Subtype.ext (Equiv.ext fun m => ?_)
      have : m ∉ supp P j := by rw [h]; simp
      exact not_not.mp ((mem_supp P).not.mp this)
    exact (lowerCover_lt P hj).ne this.symm
  by_contra hlt
  have h1 : (supp P j).card = 1 := by
    have := Finset.card_pos.mpr hne
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
  have hmem : m ∈ supp P j := by rw [hm]; simp
  set w := j.1 m
  set m' := (lowerCover P j).1.symm w with hm'
  have hm'w : (lowerCover P j).1 m' = w := Equiv.apply_symm_apply _ _
  by_cases he : m' = m
  · rw [he] at hm'w
    exact (mem_supp P).mp hmem hm'w.symm
  · have : m' ∉ supp P j := by
      rw [hm]; simpa using he
    have h2 : j.1 m' = (lowerCover P j).1 m' := not_not.mp ((mem_supp P).not.mp this)
    rw [hm'w] at h2
    exact he (j.1.injective h2)

/-- G: the minimality lemma. -/
theorem le_of_rk_lt {j x : SM P} (hj : SupIrred j) {m : Fin n} (hm : m ∈ supp P j)
    (hx : rk P (lowerCover P j) m < rk P x m) : j ≤ x := by
  have h1 := rk_lowerCover_lt P hj hm
  by_cases hy : j ⊓ x = j
  · exact inf_eq_left.mp hy
  · exfalso
    have hlt : j ⊓ x < j := lt_of_le_of_ne inf_le_left hy
    have h2 : rk P (j ⊓ x) m ≤ rk P (lowerCover P j) m := le_lowerCover P hlt m
    rw [rk_inf'] at h2
    omega

/-- H: rotations with a common man in their supports are comparable. -/
theorem comparable_of_common {j₁ j₂ : SM P} (h₁ : SupIrred j₁) (h₂ : SupIrred j₂) {m : Fin n}
    (hm₁ : m ∈ supp P j₁) (hm₂ : m ∈ supp P j₂) : j₁ ≤ j₂ ∨ j₂ ≤ j₁ := by
  have a1 := rk_lowerCover_lt P h₁ hm₁
  have a2 := rk_lowerCover_lt P h₂ hm₂
  rcases le_total (rk P (lowerCover P j₁) m) (rk P (lowerCover P j₂) m) with h | h
  · exact Or.inl (le_of_rk_lt P h₁ hm₁ (lt_of_le_of_lt h a2))
  · exact Or.inr (le_of_rk_lt P h₂ hm₂ (lt_of_le_of_lt h a1))

/-- I: for a down-set `D` of join-irreducibles, `y ≤ ⊔ D ↔ y ∈ D`. -/
theorem le_sup_iff_mem {D : Finset {a : SM P // SupIrred a}}
    (hD : ∀ y z : {a : SM P // SupIrred a}, y ≤ z → z ∈ D → y ∈ D)
    (y : {a : SM P // SupIrred a}) :
    y.1 ≤ D.sup (fun j => j.1) ↔ y ∈ D := by
  constructor
  · intro h
    obtain ⟨d, hd, hyd⟩ := (y.2.supPrime.le_finset_sup).mp h
    exact hD y d hyd hd
  · intro h
    exact Finset.le_sup (f := fun j : {a : SM P // SupIrred a} => j.1) h

end F6Package.Matching
