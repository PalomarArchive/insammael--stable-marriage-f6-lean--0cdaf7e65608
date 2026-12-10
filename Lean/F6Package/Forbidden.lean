module

public import StableMarriageF6.F6ConvexWindow

@[expose] public section

/-!
M4(b): paper Prop 3.4 (forbidden-pattern form of CI2).
`HasInduced211` is `2+1+1`, `HasInduced23` is `2+3` (mutually incomparable summands).
-/

namespace F6Package
open F6ConvexWindow

section
variable {V : Type*} [Fintype V] [PartialOrder V]

def HasInduced211 : Prop := ∃ x y c d : V,
  x < y ∧ IncRel c d ∧ IncRel x c ∧ IncRel y c ∧ IncRel x d ∧ IncRel y d

def HasInduced23 : Prop := ∃ x y c d e : V,
  x < y ∧ c < d ∧ d < e ∧
  IncRel x c ∧ IncRel y c ∧ IncRel x d ∧ IncRel y d ∧ IncRel x e ∧ IncRel y e

theorem ci2_iff_forbidden :
    CI2 (V := V) ↔ ¬ HasInduced211 (V := V) ∧ ¬ HasInduced23 (V := V) := by
  classical
  constructor
  · intro hci
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y, c, d, hxy, hcd, hxc, hyc, hxd, hyd⟩
      have hc : c ∈ Inc x ∩ Inc y := by simp [hxc, hyc]
      have hd : d ∈ Inc x ∩ Inc y := by simp [hxd, hyd]
      exact ((hci x y hxy).1 c hc d hd).elim hcd.1 hcd.2
    · rintro ⟨x, y, c, d, e, hxy, hcd, hde, hxc, hyc, hxd, hyd, hxe, hye⟩
      have hsub : ({c, d, e} : Finset V) ⊆ Inc x ∩ Inc y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp [*]
      have hcard : ({c, d, e} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact ne_of_lt hde
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ne_of_lt hcd, ne_of_lt (hcd.trans hde)⟩
      have := Finset.card_le_card hsub
      have h2 := (hci x y hxy).2
      omega
  · rintro ⟨h211, h23⟩ x y hxy
    have hchain : Chain (Inc x ∩ Inc y) := by
      intro a ha b hb
      by_contra hn
      push_neg at hn
      apply h211
      simp only [Finset.mem_inter, mem_Inc] at ha hb
      exact ⟨x, y, a, b, hxy, ⟨hn.1, hn.2⟩, ha.1, ha.2, hb.1, hb.2⟩
    refine ⟨hchain, ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcon
    have key : ∀ p q r : V, p ∈ Inc x ∩ Inc y → q ∈ Inc x ∩ Inc y → r ∈ Inc x ∩ Inc y →
        p < q → q < r → False := by
      intro p q r hp hq hr hpq hqr
      simp only [Finset.mem_inter, mem_Inc] at hp hq hr
      exact h23 ⟨x, y, p, q, r, hxy, hpq, hqr, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2⟩
    have lt_of_ne : ∀ p q : V, p ∈ Inc x ∩ Inc y → q ∈ Inc x ∩ Inc y → p ≠ q → p < q ∨ q < p := by
      intro p q hp hq hne
      exact (hchain p hp q hq).elim (fun h => Or.inl (lt_of_le_of_ne h hne))
        (fun h => Or.inr (lt_of_le_of_ne h hne.symm))
    rcases lt_of_ne a b ha hb hab with h1 | h1 <;>
    rcases lt_of_ne a c ha hc hac with h2 | h2 <;>
    rcases lt_of_ne b c hb hc hbc with h3 | h3
    · exact key a b c ha hb hc h1 h3
    · exact key a c b ha hc hb h2 h3
    · exact absurd (h1.trans h3) (lt_asymm h2)
    · exact key c a b hc ha hb h2 h1
    · exact key b a c hb ha hc h1 h2
    · exact absurd (h2.trans h3) (lt_asymm h1)
    · exact key b c a hb hc ha h3 h2
    · exact key c b a hc hb ha h3 h1
end

end F6Package
