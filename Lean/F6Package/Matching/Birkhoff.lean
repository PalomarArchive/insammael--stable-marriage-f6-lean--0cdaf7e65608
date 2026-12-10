module

public import Mathlib
public import StableMarriageF6.F6ConvexWindow

@[expose] public section

namespace F6Package.Matching

open F6ConvexWindow

attribute [local instance] Classical.propDecidable

/-- For a finite poset `V`, the number of lower sets equals the number of antichains:
a lower set is sent to its set of maximal elements, and an antichain to its generated ideal. -/
theorem natCard_lowerSet_eq_totalAntichains
    {V : Type*} [Fintype V] [PartialOrder V] :
    Nat.card (LowerSet V) = totalAntichains (V := V) := by
  have : Fintype (LowerSet V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  unfold totalAntichains
  symm
  refine Finset.card_bij
    (fun s hs => (⟨(ideal s : Set V), ?_⟩ : LowerSet V)) ?_ ?_ ?_
  · intro x y hxy hy
    obtain ⟨z, hz, hyz⟩ := mem_ideal.mp (by simpa using hy)
    simpa using mem_ideal.mpr ⟨z, hz, hxy.trans hyz⟩
  · intro s hs; exact Finset.mem_univ _
  · intro s hs t ht h
    have h' : ideal s = ideal t := by
      have := congrArg (fun D : LowerSet V => (D : Set V)) h
      ext x
      exact Set.ext_iff.mp this x
    exact ideal_injective (mem_antichains.mp hs) (mem_antichains.mp ht) h'
  · intro D _
    let s : Finset V := Finset.univ.filter (fun x => x ∈ D ∧ ∀ y ∈ D, x ≤ y → x = y)
    have hs : s ∈ antichains (V := V) := by
      rw [mem_antichains]
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact hx'.2 y hy'.1 hxy
    refine ⟨s, hs, ?_⟩
    apply LowerSet.ext
    ext x
    show x ∈ ideal s ↔ x ∈ (D : Set V)
    rw [mem_ideal]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact D.lower hxy (Finset.mem_filter.mp hy).2.1
    · intro hx
      obtain ⟨y, hxy, hy⟩ := Set.Finite.exists_le_maximal (s := (D : Set V))
        (Set.toFinite _) hx
      refine ⟨y, ?_, hxy⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1, ?_⟩
      intro z hz hyz
      exact le_antisymm hyz (hy.2 hz hyz)

/-- Birkhoff counting: a finite distributive lattice has as many elements as its
poset of sup-irreducibles has antichains. -/
theorem card_eq_totalAntichains_supIrred
    {α : Type*} [DistribLattice α] [Fintype α] [OrderBot α]
    [Fintype {a : α // SupIrred a}] :
    Fintype.card α = F6ConvexWindow.totalAntichains (V := {a : α // SupIrred a}) := by
  rw [← natCard_lowerSet_eq_totalAntichains, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr OrderIso.lowerSetSupIrred.toEquiv

end F6Package.Matching
