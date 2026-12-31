module

public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.PriceRay

/-!
# Sector tests

The sector rule works also on bands of width one, and conversely
one can check it on arbitrarily small bands, or just check a half-plane
condition on hearts.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

/-- The strict/weak half-plane of phases `(a,a+1]`. -/
@[expose] def HalfPlane (a : ℝ) (z : ℂ) : Prop :=
  0 < turnIm a z ∨ (turnIm a z = 0 ∧ turnRe a z < 0)

variable {a b p : ℝ} {z w : ℂ}

lemma HalfPlane.t_im (h : HalfPlane a z) : 0 ≤ turnIm a z :=
  h.elim le_of_lt (fun t => le_of_eq t.1.symm)

lemma HalfPlane.ne_zero (h : HalfPlane a z) : z ≠ 0 := by
  rintro rfl
  simp [HalfPlane] at h

lemma HalfPlane.add (hz : HalfPlane a z) (hw : HalfPlane a w) : HalfPlane a (z+w) := by
  rw [HalfPlane, turnRe_add, turnIm_add]
  rcases hz with h | ⟨h, k⟩
  · exact .inl (add_pos_of_pos_of_nonneg h hw.t_im)
  · rw [h, zero_add]
    exact hw.imp id (fun t => ⟨t.1, add_neg k t.2⟩)

lemma HalfPlane.not_add_one (h : HalfPlane a z) : ¬ HalfPlane (a+1) z := by
  rw [HalfPlane, turnRe_add_one, turnIm_add_one]
  rcases h with h|h <;> rintro (k|k) <;> linarith

lemma OnRay.halfPlane (r : OnRay p z) (nz : z ≠ 0) (ha : a < p) (hb : p ≤ a+1) :
    HalfPlane a z := by
  rcases hb.lt_or_eq with lt | rfl
  · exact .inl (r.turnIm_pos nz ha lt)
  · right
    have i := r.turnIm_self
    have j := r.turnRe_self
    rw [turnIm_add_one] at i
    rw [turnRe_add_one] at j
    constructor
    · simpa using i
    · linarith [norm_pos_iff.mpr nz]

lemma HalfPlane.sector (h : HalfPlane a z) (k : HalfPlane (b-1) z) (hab : a < b) :
    ∃ p ∈ Set.Ioc a b, OnRay p z := by
  have le : turnIm b z ≤ 0 := by
    rw [← sub_add_cancel b 1, turnIm_add_one, neg_nonpos]
    exact k.t_im
  obtain ⟨p, ⟨hp, hp'⟩, r⟩ := exists_onRay_of_turnIm_nonneg_nonpos hab h.t_im le
  refine ⟨p, ⟨hp.lt_of_ne ?_, hp'⟩, r⟩
  rintro rfl
  rcases h with h | h <;> linarith [r.turnIm_self, r.turnRe_self, norm_nonneg z]

variable {C : TriCat.{0}} {X : C}

namespace Cuts

lemma Ioc.mono {P : Cuts C} {x y} (h : P.Ioc x y X) (hx : a ≤ x) (hy : y ≤ b) :
    P.Ioc a b X :=
  ⟨P.high_mono h.1 hx, P.low_mono h.2 hy⟩

lemma Ioc.lt {P : Cuts C} (h : P.Ioc a b X) (nz : ¬ IsZero X) : a < b :=
  lt_of_not_ge fun le => nz (P.isZero h.1 (P.low_mono h.2 le))

variable (P : Cuts C) {Z : C → ℂ}

/-- Strict half-plane condition on each heart. -/
@[expose] def HasAngles (Z : C → ℂ) : Prop :=
  ∀ ⦃a X⦄, P.Ioc a (a+1) X → ¬ IsZero X → HalfPlane a (Z X)

lemma hasAngles_of_local (hZ : IsCharge Z) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y Y, x < y → y ≤ x + δ → P.Ioc x y Y → ¬ IsZero Y →
      ∃ p ∈ Set.Ioc x y, 0 < ‖Z Y‖ ∧ OnRay p (Z Y)) :
    P.HasAngles Z := by
  intro a
  refine fun {X} => P.induction_band (a := a) (b := a+1)
    (R := fun _ _ Y => ¬ IsZero Y → HalfPlane a (Z Y)) (by linarith) hδ ?_ ?_ X
  · intro x y Y ax xy yb w i nz
    obtain ⟨_, ⟨hp, hp'⟩, n, r⟩ := h x y Y xy w i nz
    exact r.halfPlane (norm_pos_iff.mp n) (ax.trans_lt hp) (hp'.trans yb)
  · intro x p y A X B _ _ _ _ _ t ha hb nz
    by_cases za : IsZero A
    · obtain ⟨e⟩ := t.ext.iso₂ za
      rw [hZ.iso e]
      exact hb fun z => nz (z.of_iso e)
    by_cases zb : IsZero B
    · obtain ⟨e⟩ := t.ext.iso₁ zb
      rw [← hZ.iso e]
      exact ha za
    rw [hZ t.ext]
    exact (ha za).add (hb zb)

lemma HasAngles.sector {P : Cuts C} (h : P.HasAngles Z)
    (w : b ≤ a+1) (i : P.Ioc a b X) (nz : ¬ IsZero X) :
    ∃ p ∈ Set.Ioc a b, 0 < ‖Z X‖ ∧ OnRay p (Z X) := by
  have l := h (i.mono le_rfl w) nz
  have u := h (a := b-1) (i.mono (by linarith) (by linarith)) nz
  obtain ⟨p, hp, r⟩ := l.sector u (i.lt nz)
  exact ⟨p, hp, norm_pos_iff.mpr l.ne_zero, r⟩

/-- Price constructor from half-plane tests on hearts. -/
@[expose] def toPrice (Z : C → ℂ) (hZ : IsCharge Z) (h : P.HasAngles Z) : Price C where
  toCuts := P
  Z := Z
  add t := hZ t
  sector _ w i l := h.sector w.le ⟨i, l⟩

end Cuts

namespace Price

variable (P : Price C)

lemma hasAngles : P.HasAngles P.Z :=
  P.hasAngles_of_local P.isCharge (δ := 1/2) (by norm_num)
    (fun _ _ _ xy w i => P.sector xy (by linarith) i.1 i.2)

lemma sector_le (w : b ≤ a+1) (i : P.Ioc a b X) (nz : ¬ IsZero X) :
    ∃ p ∈ Set.Ioc a b, 0 < ‖P.Z X‖ ∧ OnRay p (P.Z X) :=
  P.hasAngles.sector w i nz

lemma turnIm_nonneg (i : P.Ioc a (a+1) X) : 0 ≤ turnIm a (P.Z X) := by
  by_cases z : IsZero X
  · rw [P.Z_zero z, turnIm_zero]
  · exact (P.hasAngles i z).t_im

lemma turnIm_nonpos (i : P.Ioc (b-1) b X) : turnIm b (P.Z X) ≤ 0 := by
  rw [← sub_add_cancel b 1, turnIm_add_one, neg_nonpos]
  exact P.turnIm_nonneg (by simpa)

lemma turnIm_pos (w : b < a+1) (i : P.Ioc a b X) (nz : ¬ IsZero X) :
    0 < turnIm a (P.Z X) := by
  obtain ⟨_, ⟨h, l⟩, n, r⟩ := P.sector_le w.le i nz
  exact r.turnIm_pos (norm_pos_iff.mp n) h (l.trans_lt w)

/-- Upper bounds are closed, from the strict lower sector rule. -/
lemma low_of_forall (l : ∀ c > b, P.Low c X) : P.Low b X := by
  obtain ⟨A, B, t⟩ : ∃ A B, P.IsCut b A X B := P.exists_cut b X
  apply t.low_iff.mpr
  by_contra nz
  have i : ∀ c > b, P.Ioc b c A := fun c hc => ⟨t.high, t.low_A (l c hc)⟩
  obtain ⟨p, ⟨hp, hp'⟩, n, r⟩ :=
    P.sector_le le_rfl (i (b+1) (by linarith)) nz
  obtain ⟨c, hc, cp⟩ := exists_between hp
  exact (P.turnIm_nonpos ((i c hc).mono (by linarith) le_rfl)).not_gt
    (r.turnIm_pos (norm_pos_iff.mp n) cp (by linarith))

lemma sector_closed (w : b < a+1) (i : P.Icc a b X) (nz : ¬ IsZero X) :
    ∃ p ∈ Set.Icc a b, 0 < ‖P.Z X‖ ∧ OnRay p (P.Z X) := by
  obtain ⟨p, ⟨hp, hp'⟩, n, r⟩ :=
    P.sector_le (a := b-1) (b := b) (by linarith) ⟨i.1 (by linarith), i.2⟩ nz
  have ab : a ≤ b :=
    le_of_not_gt fun h => nz (P.isZero (i.1 h) i.2)
  refine ⟨p, ⟨le_of_not_gt fun pa => ?_, hp'⟩, n, r⟩
  obtain ⟨c, pc, ca⟩ := exists_between pa
  exact (P.turnIm_nonneg ⟨i.1 ca, P.low_mono i.2 (by linarith)⟩).not_gt
    (r.turnIm_neg (norm_pos_iff.mp n) pc (by linarith))

lemma pure_onRay (i : P.Icc p p X) : OnRay p (P.Z X) := by
  by_cases z : IsZero X
  · rw [P.Z_zero z]; exact onRay_zero p
  obtain ⟨_, ⟨h, k⟩, _, r⟩ := P.sector_closed (by linarith) i z
  rwa [le_antisymm h k]

lemma turnIm_nonneg_closed (i : P.Icc a (a+1) X) : 0 ≤ turnIm a (P.Z X) := by
  have t := P.cut a X
  have r := P.pure_onRay ⟨(t.ge_of_ge i.1).2, t.low⟩
  rw [P.add t.ext, turnIm_add, r.turnIm_self, add_zero]
  exact P.turnIm_nonneg ⟨t.high, t.low_A i.2⟩

lemma turnIm_nonpos_closed (i : P.Icc (b-1) b X) : turnIm b (P.Z X) ≤ 0 := by
  rw [← sub_add_cancel b 1, turnIm_add_one, neg_nonpos]
  exact P.turnIm_nonneg_closed (by simpa)

end Price
end OAI.NumberTheory.Langlands
