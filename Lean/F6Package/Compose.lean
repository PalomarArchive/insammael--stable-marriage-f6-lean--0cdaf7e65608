module

public import StableMarriageF6.F6RotationSupportCI2
public import StableMarriageF6.F6ConvexWindowN15

@[expose] public section

/-!
M1 (paper Thm 3.2 + Cor 2.5 + Thm 4.8): the support-geometry bridge composed with the
fifteen-element poset bound.  No new mathematics: the two frozen sources share the
`F6ConvexWindow` definitions of `WidthLE`, `CI2`, `totalAntichains`.
-/

namespace F6Package
open F6ConvexWindow F6RotationSupport
attribute [local instance] Classical.propDecidable

theorem support_totalAntichains_le_48
    {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M)
    (H6 : Fintype.card M ≤ 6)
    (HMIN : ∀ rho : R, 2 ≤ (supp rho).card)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HCAP2 : ∀ Q : Finset R, OrderConvex Q →
      (supportUnion supp Q).card ≤ 2 → Q.card ≤ 1)
    (HCAP3 : ∀ Q : Finset R, OrderConvex Q →
      (supportUnion supp Q).card ≤ 3 → Q.card ≤ 2)
    (H15 : Fintype.card R ≤ 15) :
    totalAntichains (V := R) ≤ 48 := by
  obtain ⟨hw, hci⟩ := widthLE3_and_ci2_of_rotation_support supp H6 HMIN HSHARE HCAP2 HCAP3
  exact totalAntichains_le_48 hw hci H15

end F6Package
