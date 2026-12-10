module

public import StableMarriageF6.F6ConvexWindow

@[expose] public section

/-!
M4(a): the layered poset `P_L` on `Fin L × Fin 3` (paper §6 / Prop 4.9 generalised):
`(i,a) < (j,b) ↔ i + 2 ≤ j ∨ (i + 1 = j ∧ a ≠ b)`.
Everything is proved for general `L`; `P_5` is the extremal poset with 48 antichains.
-/

namespace F6Package
open F6ConvexWindow
attribute [local instance] Classical.propDecidable

def Layered (L : ℕ) := Fin L × Fin 3

namespace Layered
variable {L : ℕ}

instance : Fintype (Layered L) := inferInstanceAs (Fintype (Fin L × Fin 3))

/-- The strict order. -/
def Lt (p q : Layered L) : Prop :=
  p.1.val + 2 ≤ q.1.val ∨ (p.1.val + 1 = q.1.val ∧ p.2 ≠ q.2)

theorem Lt.lev {p q : Layered L} (h : Lt p q) : p.1.val < q.1.val := by
  unfold Lt at h; omega

theorem Lt.trans' {p q r : Layered L} (h1 : Lt p q) (h2 : Lt q r) : Lt p r := by
  unfold Lt at *; omega

theorem Lt.irrefl' (p : Layered L) : ¬ Lt p p := fun h => by
  have := h.lev; omega

theorem Lt.asymm' {p q : Layered L} (h : Lt p q) : ¬ Lt q p := fun h' => by
  have := h.lev; have := h'.lev; omega

instance : PartialOrder (Layered L) where
  le p q := Lt p q ∨ p = q
  lt := Lt
  le_refl p := Or.inr rfl
  le_trans p q r := by
    rintro (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans' h2)
    · subst h2; exact Or.inl h1
    · subst h1; exact Or.inl h2
    · exact Or.inr (h1.trans h2)
  lt_iff_le_not_ge p q := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact h.asymm' h'
      · exact Lt.irrefl' _ h
    · rintro ⟨(h | rfl), hn⟩
      · exact h
      · exact absurd (Or.inr rfl) hn
  le_antisymm p q := by
    rintro (h1 | h1) (h2 | h2)
    · exact absurd h2 h1.asymm'
    · exact h2.symm
    · exact h1
    · exact h1

theorem le_def {p q : Layered L} : p ≤ q ↔ Lt p q ∨ p = q := Iff.rfl
theorem lt_def {p q : Layered L} : p < q ↔ Lt p q := Iff.rfl

theorem eq_iff {p q : Layered L} : p = q ↔ p.1.val = q.1.val ∧ p.2.val = q.2.val := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  change ((i, a) : Fin L × Fin 3) = (j, b) ↔ _
  simp [Prod.ext_iff, Fin.ext_iff]

/-- Incomparability in coordinates. -/
theorem incRel_iff (p q : Layered L) :
    IncRel p q ↔ (p.1.val = q.1.val ∧ p.2.val ≠ q.2.val) ∨
      (p.1.val + 1 = q.1.val ∧ p.2.val = q.2.val) ∨
      (q.1.val + 1 = p.1.val ∧ p.2.val = q.2.val) := by
  unfold IncRel
  simp only [le_def, Lt, eq_iff]
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- A layer. -/
def layer (i : Fin L) : Finset (Layered L) := Finset.univ.filter (fun x => x.1 = i)

theorem mem_layer {i : Fin L} {x : Layered L} : x ∈ layer i ↔ x.1 = i := by
  simp [layer]

theorem card_layer (i : Fin L) : (layer i).card = 3 := by
  have h := Finset.card_bij (s := layer i) (t := (Finset.univ : Finset (Fin 3)))
    (fun x _ => x.2) (fun _ _ => Finset.mem_univ _)
    (fun x hx y hy h => Prod.ext ((mem_layer.mp hx).trans (mem_layer.mp hy).symm) h)
    (fun b _ => ⟨((i, b) : Layered L), mem_layer.mpr rfl, rfl⟩)
  simpa using h

theorem antichain_of_subset_layer {s : Finset (Layered L)} {i : Fin L} (h : s ⊆ layer i) :
    Antichain s := by
  intro x hx y hy hxy
  have h1 := mem_layer.mp (h hx)
  have h2 := mem_layer.mp (h hy)
  rcases le_def.mp hxy with h' | h'
  · have := h'.lev
    rw [h1, ← h2] at this
    omega
  · exact h'

theorem eq_pair_of_cross {s : Finset (Layered L)} (hs : Antichain s) {x y : Layered L}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x.1.val + 1 = y.1.val) (hc : x.2.val = y.2.val) :
    s = {x, y} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_contra hn
    push_neg at hn
    have h1 := (incRel_iff z x).mp (antichain_inc hs hz hx hn.1)
    have h2 := (incRel_iff z y).mp (antichain_inc hs hz hy hn.2)
    have e1 : ¬ (z.1.val = x.1.val ∧ z.2.val = x.2.val) := fun h => hn.1 (eq_iff.mpr h)
    have e2 : ¬ (z.1.val = y.1.val ∧ z.2.val = y.2.val) := fun h => hn.2 (eq_iff.mpr h)
    omega
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

theorem classify {s : Finset (Layered L)} (hs : Antichain s) :
    (∀ x ∈ s, ∀ y ∈ s, x.1 = y.1) ∨
      ∃ x y, x ∈ s ∧ y ∈ s ∧ x.1.val + 1 = y.1.val ∧ x.2 = y.2 ∧ s = {x, y} := by
  by_cases hall : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨x, hx, y, hy, hne⟩ := hall
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hne' : x.1.val ≠ y.1.val := fun h => hne (Fin.ext h)
    rcases (incRel_iff x y).mp (antichain_inc hs hx hy hxy) with ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hne'
    · exact ⟨x, y, hx, hy, h1, Fin.ext h2, eq_pair_of_cross hs hx hy h1 h2⟩
    · refine ⟨y, x, hy, hx, h1, (Fin.ext h2).symm, ?_⟩
      rw [eq_pair_of_cross hs hy hx h1 h2.symm]

theorem widthLE3 (L : ℕ) : WidthLE (V := Layered L) 3 := by
  intro s hs
  rcases classify hs with hall | ⟨x, y, _, _, _, _, rfl⟩
  · have : s.card ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card_of_injOn (fun x => x.2) (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro x hx y hy h
        exact Prod.ext (hall x hx y hy) h)
    simpa using this
  · exact Finset.card_le_two.trans (by norm_num)

theorem A3_pos {L : ℕ} (hL : 1 ≤ L) : 0 < Ak (V := Layered L) 3 := by
  unfold Ak
  apply Finset.card_pos.mpr
  refine ⟨layer (⟨0, hL⟩ : Fin L), ?_⟩
  rw [Finset.mem_filter, mem_antichains]
  exact ⟨antichain_of_subset_layer (Finset.Subset.refl _), card_layer _⟩

theorem ci2 (L : ℕ) : CI2 (V := Layered L) := by
  intro x y hxy
  have hxy' : Lt x y := hxy
  by_cases hcase : x.1.val + 2 ≤ y.1.val
  · have hsub : ∀ z ∈ Inc x ∩ Inc y, ∀ w ∈ Inc x ∩ Inc y, z = w := by
      intro z hz w hw
      simp only [Finset.mem_inter, mem_Inc, incRel_iff] at hz hw
      rw [eq_iff]
      omega
    refine ⟨fun a ha b hb => Or.inl (le_of_eq (hsub a ha b hb)), ?_⟩
    have := Finset.card_le_one.mpr hsub
    omega
  · have hy1 : x.1.val + 1 = y.1.val := by unfold Lt at hxy'; omega
    have hy2 : x.2 ≠ y.2 := by unfold Lt at hxy'; omega
    have hy2' : x.2.val ≠ y.2.val := fun h => hy2 (Fin.ext h)
    set t1 : Layered L := (x.1, y.2) with ht1
    set t2 : Layered L := (y.1, x.2) with ht2
    have hZ : ∀ z ∈ Inc x ∩ Inc y, z = t1 ∨ z = t2 := by
      intro z hz
      simp only [Finset.mem_inter, mem_Inc, incRel_iff] at hz
      rw [eq_iff, eq_iff]
      simp only [ht1, ht2]
      omega
    have hlt : t1 < t2 := by
      show Lt t1 t2
      unfold Lt
      right
      refine ⟨by simp [ht1, ht2, hy1], ?_⟩
      simpa [ht1, ht2] using fun h => hy2 (h.symm)
    refine ⟨?_, ?_⟩
    · intro a ha b hb
      rcases hZ a ha with rfl | rfl <;> rcases hZ b hb with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl hlt.le
      · exact Or.inr hlt.le
      · exact Or.inl le_rfl
    · have hsub : Inc x ∩ Inc y ⊆ {t1, t2} := by
        intro z hz
        simpa using hZ z hz
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-! ### Counting the antichains -/

/-- Nonempty subsets of a single layer. -/
noncomputable def F1 (L : ℕ) : Finset (Finset (Layered L)) :=
  Finset.univ.biUnion (fun i : Fin L => (layer i).powerset.erase ∅)

/-- Lower element `(i,a)` of the cross pair. -/
def crossL (L : ℕ) (p : Fin (L - 1) × Fin 3) : Layered L :=
  ((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin L), p.2)

/-- Upper element `(i+1,a)` of the cross pair. -/
def crossR (L : ℕ) (p : Fin (L - 1) × Fin 3) : Layered L :=
  ((⟨p.1.val + 1, by have := p.1.isLt; omega⟩ : Fin L), p.2)

/-- The cross pair `{(i,a),(i+1,a)}` indexed by `i < L - 1` and `a`. -/
noncomputable def cross (L : ℕ) (p : Fin (L - 1) × Fin 3) : Finset (Layered L) :=
  {crossL L p, crossR L p}

theorem mem_cross {L : ℕ} {p : Fin (L - 1) × Fin 3} {u : Layered L} :
    u ∈ cross L p ↔ u = crossL L p ∨ u = crossR L p := by
  unfold cross
  exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)

noncomputable def F2 (L : ℕ) : Finset (Finset (Layered L)) := Finset.univ.image (cross L)

theorem cross_antichain (L : ℕ) (p : Fin (L - 1) × Fin 3) : Antichain (cross L p) := by
  intro u hu v hv huv
  rw [mem_cross] at hu hv
  rcases le_def.mp huv with h | h
  · exfalso
    unfold Lt at h
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [crossL, crossR] at h; omega
  · exact h

theorem mem_F1 {s : Finset (Layered L)} :
    s ∈ F1 L ↔ s ≠ ∅ ∧ ∃ i, s ⊆ layer i := by
  simp only [F1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_powerset]
  constructor
  · rintro ⟨i, h0, hs⟩; exact ⟨h0, i, hs⟩
  · rintro ⟨h0, i, hs⟩; exact ⟨i, h0, hs⟩

theorem antichains_eq (L : ℕ) : antichains (V := Layered L) = insert ∅ (F1 L ∪ F2 L) := by
  ext s
  simp only [mem_antichains, Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hs
    by_cases h0 : s = ∅
    · exact Or.inl h0
    · right
      rcases classify hs with hall | ⟨x, y, hx, hy, hxy, hc, rfl⟩
      · left
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        exact mem_F1.mpr ⟨h0, x.1, fun z hz => mem_layer.mpr (hall z hz x hx)⟩
      · right
        simp only [F2, Finset.mem_image, Finset.mem_univ, true_and]
        have hlt := y.1.isLt
        refine ⟨(⟨x.1.val, by omega⟩, x.2), ?_⟩
        have e1 : crossL L (⟨x.1.val, by omega⟩, x.2) = x := rfl
        have e2 : crossR L (⟨x.1.val, by omega⟩, x.2) = y :=
          Prod.ext (Fin.ext hxy) hc
        unfold cross
        rw [e1, e2]
  · rintro (rfl | h | h)
    · intro x hx; simp at hx
    · obtain ⟨_, i, hi⟩ := mem_F1.mp h
      exact antichain_of_subset_layer hi
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact cross_antichain L p

theorem card_F1 (L : ℕ) : (F1 L).card = 7 * L := by
  unfold F1
  rw [Finset.card_biUnion]
  · have : ∀ i : Fin L, ((layer i).powerset.erase ∅).card = 7 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
        Finset.card_powerset, card_layer]
      norm_num
    simp [this, mul_comm]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro s hs hs'
    rw [Finset.mem_erase, Finset.mem_powerset] at hs hs'
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs.1
    exact hij ((mem_layer.mp (hs.2 hx)).symm.trans (mem_layer.mp (hs'.2 hx)))

theorem cross_injective (L : ℕ) : Function.Injective (cross L) := by
  intro p q h
  have h1 : crossL L p ∈ cross L q := by
    rw [← h]; exact mem_cross.mpr (Or.inl rfl)
  have h2 : crossR L p ∈ cross L q := by
    rw [← h]; exact mem_cross.mpr (Or.inr rfl)
  rw [mem_cross] at h1 h2
  have hp := p.1.isLt
  have hq := q.1.isLt
  have key : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (have e1 := eq_iff.mp h1; have e2 := eq_iff.mp h2
       simp only [crossL, crossR] at e1 e2; omega)
  exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)

theorem card_F2 (L : ℕ) : (F2 L).card = 3 * (L - 1) := by
  unfold F2
  rw [Finset.card_image_of_injective _ (cross_injective L)]
  simp [mul_comm]

theorem disjoint_F1_F2 (L : ℕ) : Disjoint (F1 L) (F2 L) := by
  apply Finset.disjoint_left.mpr
  intro s h1 h2
  obtain ⟨_, i, hi⟩ := mem_F1.mp h1
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h2
  have m1 : crossL L p ∈ cross L p := mem_cross.mpr (Or.inl rfl)
  have m2 : crossR L p ∈ cross L p := mem_cross.mpr (Or.inr rfl)
  have a1 := mem_layer.mp (hi m1)
  have a2 := mem_layer.mp (hi m2)
  have : p.1.val = p.1.val + 1 := congrArg Fin.val (a1.trans a2.symm)
  omega

theorem empty_notMem (L : ℕ) : (∅ : Finset (Layered L)) ∉ F1 L ∪ F2 L := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (mem_F1.mp h).1 rfl
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    have : (cross L p).Nonempty := Finset.insert_nonempty _ _
    rw [hp] at this
    simp at this

theorem totalAntichains_add_two {L : ℕ} (hL : 1 ≤ L) :
    totalAntichains (V := Layered L) + 2 = 10 * L := by
  unfold totalAntichains
  rw [antichains_eq, Finset.card_insert_of_notMem (empty_notMem L),
    Finset.card_union_of_disjoint (disjoint_F1_F2 L), card_F1, card_F2]
  omega

end Layered

theorem layered_widthLE3 (L : ℕ) : WidthLE (V := Layered L) 3 := Layered.widthLE3 L

theorem layered_A3_pos {L : ℕ} (hL : 1 ≤ L) : 0 < Ak (V := Layered L) 3 := Layered.A3_pos hL

theorem layered_CI2 (L : ℕ) : CI2 (V := Layered L) := Layered.ci2 L

theorem layered_totalAntichains {L : ℕ} (hL : 1 ≤ L) :
    totalAntichains (V := Layered L) + 2 = 10 * L := Layered.totalAntichains_add_two hL

theorem layered_five_totalAntichains : totalAntichains (V := Layered 5) = 48 := by
  have := layered_totalAntichains (L := 5) (by norm_num)
  omega

end F6Package
