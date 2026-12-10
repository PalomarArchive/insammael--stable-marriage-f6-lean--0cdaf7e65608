module

public import F6Package.Matching.Execution
public import F6Package.Matching.Birkhoff
public import F6Package.LowerBoundDS3

@[expose] public section

/-!
Stage 2, N5 (blueprint M): `f(6) = 48` for the package copy of `Profile`.
-/

noncomputable section

namespace F6Package.Matching

open Finset
attribute [local instance] Classical.propDecidable

theorem card_le_48 (P : Profile 6) : P.stableMatchings.card ≤ 48 := by
  rw [card_stableMatchings_eq]
  by_cases hne : Nonempty (SM P)
  · let _ : BoundedOrder (SM P) := Fintype.toBoundedOrder _
    have h1 : Fintype.card (SM P) = F6ConvexWindow.totalAntichains (V := Irr P) :=
      card_eq_totalAntichains_supIrred
    rw [h1]
    refine F6Package.execution_totalAntichains_le_48 (suppJ P) (by simp) ?_ (convexExecution (P := P))
    intro r s h
    obtain ⟨m, hm⟩ := h
    simp only [Finset.mem_inter] at hm
    exact comparable_of_common P r.2 s.2 hm.1 hm.2
  · rw [not_nonempty_iff] at hne
    simp

theorem max_stable_matchings_six_pkg :
    IsGreatest {k : ℕ | ∃ P : Profile 6, P.stableMatchings.card = k} 48 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨mr, wr, f, hf, hs⟩ := F6Package.LowerBound.ds3_raw
    refine ⟨⟨mr, wr⟩, le_antisymm (card_le_48 _) ?_⟩
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin 48)),
        f i ∈ Profile.stableMatchings (⟨mr, wr⟩ : Profile 6) := by
      intro i _
      unfold Profile.stableMatchings
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs i
    have := Finset.card_le_card_of_injOn f hmaps hf.injOn
    simpa using this
  · rintro k ⟨P, rfl⟩
    exact card_le_48 P

end F6Package.Matching
