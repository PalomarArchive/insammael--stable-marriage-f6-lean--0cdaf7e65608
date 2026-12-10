module

public import StableMarriageF6.F6ConvexWindowFull
public import StableMarriageF6.F6ConvexWindowN15
public import F6Package.Execution

@[expose] public section

/-!
M3: general (no `n ≤ 15`) forms of Cor 4.3, Lemma 4.6 and Prop 3.1.
-/

namespace F6Package
open F6ConvexWindow F6RotationSupport
attribute [local instance] Classical.propDecidable

/-- Paper Cor 4.3 (linear antichain growth), general form. -/
theorem linear_growth {V : Type*} [Fintype V] [PartialOrder V]
    (hw : WidthLE (V := V) 3) (hci : CI2 (V := V)) (hpos : 0 < Ak (V := V) 3) :
    totalAntichains (V := V) + 2 ≤ 3 * Fintype.card V + (Fintype.card V - 1) / 2 := by
  have h1 := F6ConvexWindowFull.T1 hw hci hpos
  have h2 := F6ConvexWindowFull.T2 hw hci hpos
  have he := antichain_count_width3 hw
  omega

/-- Paper Lemma 4.6 (width two), general form: same proof as
`F6ConvexWindow.target4_antichains36_two_chains` without the final `n ≤ 15` arithmetic. -/
theorem width_two_bound {V : Type*} [Fintype V] [PartialOrder V]
    (hw : WidthLE (V := V) 2) (hci : CI2 (V := V)) (hn : 2 ≤ Fintype.card V) :
    totalAntichains (V := V) + 1 ≤ 2 * Fintype.card V + Fintype.card V / 2 := by
  classical
  obtain ⟨d⟩ := width2_chain_decomposition (V := V) hw
  have he := antichain_count_width2 hw
  have hrow0 := two_chain_degree_eq_A2 d 0
  have hrow1 := two_chain_degree_eq_A2 d 1
  by_cases h0 : (d.part 0).Nonempty
  · by_cases h1 : (d.part 1).Nonempty
    · have hb0 := chain_degree_bound hci (d.chain_fiber 0) h0
      have hb1 := chain_degree_bound hci (d.chain_fiber 1) h1
      change (∑ x ∈ d.part 0, (Inc x).card) + 2 ≤ Fintype.card V + (d.part 0).card at hb0
      change (∑ x ∈ d.part 1, (Inc x).card) + 2 ≤ Fintype.card V + (d.part 1).card at hb1
      rw [hrow0] at hb0
      rw [hrow1] at hb1
      have hp := d.parts_card
      simp only [Fin.sum_univ_two] at hp
      omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp h1
      rw [hempty, Finset.sum_empty] at hrow1
      omega
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h0
    rw [hempty, Finset.sum_empty] at hrow0
    omega

section Prop31
variable {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]

/-- Paper Prop 3.1, first inequality: `|B(Z)| ≤ N - 3`. -/
theorem commonInc_support_budget (supp : R → Finset M)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HCAP2 : ∀ Q : Finset R, OrderConvex Q →
      (supportUnion supp Q).card ≤ 2 → Q.card ≤ 1)
    {alpha beta : R} (hab : alpha < beta) :
    (supportUnion supp (commonInc alpha beta)).card + 3 ≤ Fintype.card M := by
  have hthree := three_le_card_interval_supportUnion supp HCAP2 hab
  have hdisj := interval_commonInc_supportUnion_disjoint supp HSHARE alpha beta
  have hsum := Finset.card_union_of_disjoint hdisj
  have hmen := (supportUnion supp (interval alpha beta) ∪
    supportUnion supp (commonInc alpha beta)).card_le_univ
  omega

/-- Paper Prop 3.1, second inequality: an antichain in `Z` has `2|s| + 3 ≤ N`
(equivalently width(Z) ≤ ⌊(N-3)/2⌋). -/
theorem commonInc_antichain_budget (supp : R → Finset M)
    (HMIN : ∀ rho : R, 2 ≤ (supp rho).card)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HCAP2 : ∀ Q : Finset R, OrderConvex Q →
      (supportUnion supp Q).card ≤ 2 → Q.card ≤ 1)
    {alpha beta : R} (hab : alpha < beta)
    {s : Finset R} (hs : s ⊆ commonInc alpha beta) (ha : F6ConvexWindow.Antichain s) :
    2 * s.card + 3 ≤ Fintype.card M := by
  have h1 := two_mul_card_antichain_le_supportUnion supp HMIN HSHARE ha
  have hsub : supportUnion supp s ⊆ supportUnion supp (commonInc alpha beta) := by
    intro m hm
    obtain ⟨rho, hrho, hmr⟩ := mem_supportUnion.mp hm
    exact mem_supportUnion.mpr ⟨rho, hs hrho, hmr⟩
  have h2 := Finset.card_le_card hsub
  have h3 := commonInc_support_budget supp HSHARE HCAP2 hab
  omega

/-- Paper Prop 3.1, third inequality: `|Z| ≤ C(N-3, 2)`. -/
theorem commonInc_card_budget (supp : R → Finset M)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HEXEC : F6Package.ConvexExecution supp) {alpha beta : R} (hab : alpha < beta) :
    (commonInc alpha beta).card ≤ (Fintype.card M - 3).choose 2 := by
  obtain ⟨e, T, _⟩ := HEXEC (commonInc alpha beta) (commonInc_orderConvex alpha beta)
  have hb := commonInc_support_budget supp HSHARE (hcap2_of_execution HEXEC) hab
  have hbc : Fintype.card (supportUnion supp (commonInc alpha beta)) =
      (supportUnion supp (commonInc alpha beta)).card := Fintype.card_coe _
  have hinc := T.incidence_bounds
  set b := (supportUnion supp (commonInc alpha beta)).card with hbdef
  have hmul : b * (b - 1) ≤ (Fintype.card M - 3) * (Fintype.card M - 3 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hbc] at hinc
  have h2 : 2 * (commonInc alpha beta).card ≤ (Fintype.card M - 3) * (Fintype.card M - 3 - 1) :=
    hinc.1.trans (hinc.2.trans hmul)
  rw [Nat.choose_two_right]
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

end Prop31

end F6Package
