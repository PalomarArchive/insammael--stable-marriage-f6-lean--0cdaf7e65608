module

public import F6Package.Execution
public import F6Package.Matching.Irreducible

@[expose] public section

/-!
Stage 2, N4 (blueprint lemmas K, L): every order-convex set `Q` of join-irreducible stable
matchings is executed as a token run on the men of its supports.  Hence the support map
of the join-irreducibles satisfies the hypothesis `ConvexExecution` of `F6Package`.
-/

noncomputable section

namespace F6Package.Matching

open Finset

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable

/-- An enumeration of a finite subset of a poset that is compatible with the order. -/
theorem exists_enum {V : Type*} [PartialOrder V] (Q : Finset V) :
    ∃ e : Fin Q.card ≃ Q, ∀ i k, (e i : V) < (e k : V) → i < k := by
  let Q' : Finset (LinearExtension V) := Q
  let o : Fin Q.card ≃o Q' := Finset.orderIsoOfFin Q' rfl
  let e : Fin Q.card ≃ Q := o.toEquiv
  refine ⟨e, ?_⟩
  intro i k h
  have h1 : toLinearExtension ((e i : Q) : V) < toLinearExtension ((e k : Q) : V) := by
    refine lt_of_le_of_ne (toLinearExtension.monotone h.le) ?_
    intro he
    exact h.ne he
  exact o.lt_iff_lt.mp h1

variable {n : ℕ} (P : Profile n) [OrderBot (SM P)]

/-- The join-irreducible stable matchings. -/
abbrev Irr : Type := {a : SM P // SupIrred a}

/-- The male support map of the join-irreducibles. -/
def suppJ (j : Irr P) : Finset (Fin n) := supp P j.1

section Run

variable {P} (Q : Finset (Irr P)) (e : Fin Q.card ≃ Q)

/-- The join-irreducibles outside `Q` that lie below some element of `Q`. -/
def D0 : Finset (Irr P) := Finset.univ.filter (fun y => y ∉ Q ∧ ∃ z ∈ Q, y ≤ z)

/-- The down-set `D₀ ∪ {e k | k < t}`. -/
def PS (t : ℕ) : Finset (Irr P) :=
  D0 Q ∪ (Finset.univ.filter (fun k : Fin Q.card => k.val < t)).image (fun k => (e k : Irr P))

/-- The stable matching reached after `t` steps. -/
def xs (t : ℕ) : SM P := (PS Q e t).sup (fun j => j.1)

theorem mem_PS {t : ℕ} {y : Irr P} :
    y ∈ PS Q e t ↔ (y ∉ Q ∧ ∃ z ∈ Q, y ≤ z) ∨ ∃ k : Fin Q.card, k.val < t ∧ (e k : Irr P) = y := by
  simp [PS, D0]

theorem PS_lower (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) (t : ℕ) :
    ∀ y z : Irr P, y ≤ z → z ∈ PS Q e t → y ∈ PS Q e t := by
  intro y z hyz hz
  rw [mem_PS] at hz ⊢
  rcases hz with ⟨hzQ, c, hc, hzc⟩ | ⟨k, hk, rfl⟩
  · left
    have hyQ : y ∉ Q := fun hy => hzQ (hQ y hy c hc z hyz hzc)
    exact ⟨hyQ, c, hc, hyz.trans hzc⟩
  · by_cases hyQ : y ∈ Q
    · right
      refine ⟨e.symm ⟨y, hyQ⟩, ?_, by simp⟩
      rcases hyz.eq_or_lt with h | h
      · have : e.symm ⟨y, hyQ⟩ = k := by
          apply e.injective; simp [h]
        rw [this]; exact hk
      · have := henum (e.symm ⟨y, hyQ⟩) k (by simpa using h)
        exact lt_trans this hk
    · left
      exact ⟨hyQ, (e k : Irr P), (e k).2, hyz⟩

theorem le_xs_iff (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) (t : ℕ) (y : Irr P) :
    y.1 ≤ xs Q e t ↔ y ∈ PS Q e t :=
  le_sup_iff_mem P (PS_lower Q e hQ henum t) y

theorem PS_succ (k : Fin Q.card) :
    PS Q e (k.val + 1) = insert (e k : Irr P) (PS Q e k.val) := by
  ext y
  simp only [mem_PS, Finset.mem_insert]
  constructor
  · rintro (h | ⟨k', hk', rfl⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
      · exact Or.inr (Or.inr ⟨k', h, rfl⟩)
      · left; rw [Fin.ext h]
  · rintro (rfl | h | ⟨k', hk', rfl⟩)
    · right; exact ⟨k, Nat.lt_succ_self _, rfl⟩
    · exact Or.inl h
    · right; exact ⟨k', Nat.lt_succ_of_lt hk', rfl⟩

theorem xs_succ (k : Fin Q.card) : xs Q e (k.val + 1) = (e k).1.1 ⊔ xs Q e k.val := by
  unfold xs
  rw [PS_succ, Finset.sup_insert]

theorem not_le_xs (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) (k : Fin Q.card) :
    ¬ (e k).1.1 ≤ xs Q e k.val := by
  rw [le_xs_iff Q e hQ henum, mem_PS]
  rintro (⟨h, _⟩ | ⟨l, hl, hle⟩)
  · exact h (e k).2
  · have : l = k := e.injective (Subtype.ext hle)
    subst this
    exact lt_irrefl _ hl

theorem lowerCover_le_xs (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) (k : Fin Q.card) :
    lowerCover P (e k).1.1 ≤ xs Q e k.val := by
  unfold lowerCover
  refine Finset.sup_le (fun x hx => ?_)
  have hxj : x < (e k).1.1 := (Finset.mem_filter.mp hx).2
  obtain ⟨s, hs, hsirr⟩ := exists_supIrred_decomposition x
  show x ≤ _
  rw [← hs]
  refine Finset.sup_le (fun b hb => ?_)
  have hbx : b ≤ x := by rw [← hs]; exact Finset.le_sup (f := id) hb
  have hblt : b < (e k).1.1 := lt_of_le_of_lt hbx hxj
  have hb' : (⟨b, hsirr hb⟩ : Irr P) ∈ PS Q e k.val := by
    rw [mem_PS]
    by_cases hbQ : (⟨b, hsirr hb⟩ : Irr P) ∈ Q
    · right
      refine ⟨e.symm ⟨_, hbQ⟩, ?_, by simp⟩
      exact henum _ _ (by simp only [Equiv.apply_symm_apply]; exact hblt)
    · left
      exact ⟨hbQ, (e k : Irr P), (e k).2, hblt.le⟩
  exact Finset.le_sup (f := fun j : Irr P => j.1) hb'

theorem rk_xs_step (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) (k : Fin Q.card) (m : Fin n) :
    (m ∈ suppJ P (e k) → rk P (xs Q e k.val) m < rk P (xs Q e (k.val + 1)) m) ∧
    (m ∉ suppJ P (e k) → rk P (xs Q e (k.val + 1)) m = rk P (xs Q e k.val) m) := by
  have hj := (e k).1.2
  have h4 : rk P (lowerCover P (e k).1.1) m ≤ rk P (xs Q e k.val) m :=
    lowerCover_le_xs Q e hQ henum k m
  rw [xs_succ, rk_sup']
  constructor
  · intro hm
    have h1 := rk_lowerCover_lt P hj hm
    have h3 : ¬ rk P (lowerCover P (e k).1.1) m < rk P (xs Q e k.val) m := fun hx =>
      not_le_xs Q e hQ henum k (le_of_rk_lt P hj hm hx)
    omega
  · intro hm
    have h1 := (not_mem_supp_iff P).mp hm
    omega

end Run

section Token

open F6RotationSupport F6SmallBlockTokenCapacity

variable {P} (Q : Finset (Irr P)) (e : Fin Q.card ≃ Q)

theorem supp_subset (i : Fin Q.card) : suppJ P (e i) ⊆ supportUnion (suppJ P) Q := by
  intro m hm
  unfold supportUnion
  simp only [Finset.mem_biUnion]
  exact ⟨(e i : Irr P), (e i).2, hm⟩

theorem rk_xs_outside (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) {m : Fin n}
    (hm : m ∉ supportUnion (suppJ P) Q) :
    ∀ t, t ≤ Q.card → rk P (xs Q e t) m = rk P (xs Q e 0) m := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htq : t < Q.card := ht
    have hmk : m ∉ suppJ P (e ⟨t, htq⟩) := fun h => hm (supp_subset Q e ⟨t, htq⟩ h)
    exact ((rk_xs_step Q e hQ henum ⟨t, htq⟩ m).2 hmk).trans (ih htq.le)

/-- The permutation of the men moving the partner of `x₀` to the partner of `x_t`. -/
def sigma (t : ℕ) : Equiv.Perm (Fin n) := (xs Q e t).1.trans (xs Q e 0).1.symm

theorem sigma_fix (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) {t : ℕ} (ht : t ≤ Q.card)
    {m : Fin n} (hm : m ∉ supportUnion (suppJ P) Q) : sigma Q e t m = m := by
  have h := (partner_eq_iff P (xs Q e t) (xs Q e 0) m).mpr (rk_xs_outside Q e hQ henum hm t ht)
  unfold sigma
  simp only [Equiv.trans_apply, h, Equiv.symm_apply_apply]

theorem sigma_mem (hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q)
    (henum : ∀ i k, (e i : Irr P) < (e k : Irr P) → i < k) {t : ℕ} (ht : t ≤ Q.card)
    (m : Fin n) : m ∈ supportUnion (suppJ P) Q ↔ sigma Q e t m ∈ supportUnion (suppJ P) Q := by
  constructor
  · intro hm
    by_contra h
    have h2 : sigma Q e t (sigma Q e t m) = sigma Q e t m := sigma_fix Q e hQ henum ht h
    have := (sigma Q e t).injective h2
    exact h (by rw [this]; exact hm)
  · intro hm
    by_contra h
    have := sigma_fix Q e hQ henum ht h
    exact h (by rw [← this]; exact hm)

end Token

section Final

open F6RotationSupport F6SmallBlockTokenCapacity

variable {P}

/-- L: every order-convex set of join-irreducibles is executed as a token run. -/
theorem convexExecution : F6Package.ConvexExecution (R := Irr P) (M := Fin n) (suppJ P) := by
  intro Q hQ0
  have hQ : ∀ x ∈ Q, ∀ z ∈ Q, ∀ y : Irr P, x ≤ y → y ≤ z → y ∈ Q := hQ0
  obtain ⟨e, henum⟩ := exists_enum Q
  refine ⟨e, { support := fun i => (suppJ P (e i)).subtype (· ∈ supportUnion (suppJ P) Q)
               state := fun i => (sigma Q e i.val).subtypePerm
                 (fun m => (sigma_mem Q e hQ henum (Nat.lt_succ_iff.mp i.2) m).symm)
               rank := fun b t => (P.menRank b.1 ((xs Q e 0).1 t.1) : ℕ)
               HMIN := ?_, HOUT := ?_, HWORSE := ?_ }, ?_⟩
  · intro i
    show 2 ≤ ((suppJ P (e i)).subtype (· ∈ supportUnion (suppJ P) Q)).card
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => supp_subset Q e i hx)]
    exact two_le_card_supp P (e i).1.2
  · intro i b hb
    have hb' : b.1 ∉ suppJ P (e i) := fun h => hb (Finset.mem_subtype.mpr h)
    have h := (partner_eq_iff P (xs Q e (i.val + 1)) (xs Q e i.val) b.1).mpr
      ((rk_xs_step Q e hQ henum i b.1).2 hb')
    apply Subtype.ext
    simp only [Fin.val_castSucc, Fin.val_succ, Equiv.Perm.subtypePerm_apply, sigma,
      Equiv.trans_apply, h]
  · intro i b hb
    have hb' : b.1 ∈ suppJ P (e i) := Finset.mem_subtype.mp hb
    have h := (rk_xs_step Q e hQ henum i b.1).1 hb'
    simp only [Fin.val_castSucc, Fin.val_succ, Equiv.Perm.subtypePerm_apply, sigma,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    exact h
  · intro i
    show ((suppJ P (e i)).subtype (· ∈ supportUnion (suppJ P) Q)).map
      (Function.Embedding.subtype _) = suppJ P (e i)
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem (fun x hx => supp_subset Q e i hx)

end Final

end F6Package.Matching
