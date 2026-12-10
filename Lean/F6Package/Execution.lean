module

public import StableMarriageF6.F6SmallBlockTokenCapacity
public import F6Package.Compose

@[expose] public section

/-!
M2 (paper Lemma 2.1, Lemma 2.2 token model, Cor 2.4): the linking hypothesis
`ConvexExecution` and the four consequences used by the support bridge.
-/

namespace F6Package
open F6ConvexWindow F6RotationSupport F6SmallBlockTokenCapacity
attribute [local instance] Classical.propDecidable

/-- Paper Lemma 2.1 + token model of Lemma 2.2: every order-convex Q is listed by
`e` and executed as a token run on the men `supportUnion supp Q`; the support at
step i is the male support of the rotation `e i`. -/
def ConvexExecution {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M) : Prop :=
  ∀ Q : Finset R, OrderConvex Q →
    ∃ (e : Fin Q.card ≃ Q)
      (T : TokenRun (supportUnion supp Q) (supportUnion supp Q) Q.card),
      ∀ i : Fin Q.card,
        (T.support i).map (Function.Embedding.subtype (· ∈ supportUnion supp Q))
          = supp (e i)

section
variable {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M] {supp : R → Finset M}

theorem hmin_of_execution (HEXEC : ConvexExecution supp) :
    ∀ rho : R, 2 ≤ (supp rho).card := by
  intro rho
  have hconv : OrderConvex ({rho} : Finset R) := by
    intro x hx z hz y hxy hyz
    rw [Finset.mem_singleton] at hx hz ⊢
    subst hx; subst hz
    exact le_antisymm hyz hxy
  obtain ⟨e, T, hT⟩ := HEXEC {rho} hconv
  have hc : ({rho} : Finset R).card = 1 := Finset.card_singleton rho
  let i : Fin ({rho} : Finset R).card := ⟨0, by omega⟩
  have h1 := T.HMIN i
  have h2 := hT i
  have h3 : ((e i : ({rho} : Finset R)) : R) = rho := Finset.mem_singleton.mp (e i).2
  rw [h3] at h2
  have h4 := congrArg Finset.card h2
  rw [Finset.card_map] at h4
  omega

theorem hcap2_of_execution (HEXEC : ConvexExecution supp) :
    ∀ Q : Finset R, OrderConvex Q → (supportUnion supp Q).card ≤ 2 → Q.card ≤ 1 := by
  intro Q hQ hb
  obtain ⟨e, T, _⟩ := HEXEC Q hQ
  have hB : Fintype.card (supportUnion supp Q) ≤ 2 := by
    rw [Fintype.card_coe]; exact hb
  exact T.TWO_SITE_CAPACITY hB

theorem hcap3_of_execution (HEXEC : ConvexExecution supp) :
    ∀ Q : Finset R, OrderConvex Q → (supportUnion supp Q).card ≤ 3 → Q.card ≤ 2 := by
  intro Q hQ hb
  obtain ⟨e, T, _⟩ := HEXEC Q hQ
  have hB : Fintype.card (supportUnion supp Q) ≤ 3 := by
    rw [Fintype.card_coe]; exact hb
  exact T.THREE_SITE_CAPACITY hB

theorem card_le_15_of_execution (H6 : Fintype.card M ≤ 6) (HEXEC : ConvexExecution supp) :
    Fintype.card R ≤ 15 := by
  have hconv : OrderConvex (Finset.univ : Finset R) := by
    intro x _ z _ y _ _; exact Finset.mem_univ y
  obtain ⟨e, T, _⟩ := HEXEC Finset.univ hconv
  have hB : Fintype.card (supportUnion supp Finset.univ) ≤ 6 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans H6
  have := (T.SIX_SITE_INCIDENCE_OPTIONAL hB).2
  simpa [Finset.card_univ] using this

end

theorem execution_totalAntichains_le_48
    {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]
    (supp : R → Finset M)
    (H6 : Fintype.card M ≤ 6)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HEXEC : ConvexExecution supp) :
    totalAntichains (V := R) ≤ 48 :=
  support_totalAntichains_le_48 supp H6 (hmin_of_execution HEXEC) HSHARE
    (hcap2_of_execution HEXEC) (hcap3_of_execution HEXEC)
    (card_le_15_of_execution H6 HEXEC)

end F6Package
