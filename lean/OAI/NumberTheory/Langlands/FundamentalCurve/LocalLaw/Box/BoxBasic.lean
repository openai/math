module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Box

/-! Basic box and erosion lemmas. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Topology

namespace Box

variable {D : Type} [Group D] [TopologicalSpace D] {I : Type} [Fintype I] {w : I → ℝ} (B : Box D w)

lemma rk_top (hw : ∀ i, 0 < w i) : rk (⊤ : B.L) = ∏ i, w i := by
  rw [← B.cube.total, B.cube_law, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc_pi,
    ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal (hw _).le]

lemma rk_top_pos (hw : ∀ i, 0 < w i) : 0 < rk (⊤ : B.L) := by
  rw [rk_top _ hw]
  exact Finset.prod_pos (fun _ _ => hw _)

lemma ae_mem : ∀ᵐ x ∂B.cube.law, x ∈ Icc (-w) 0 := by
  rw [B.cube_law]; exact ae_restrict_mem measurableSet_Icc

lemma ae_ne (i : I) (t : ℝ) : ∀ᵐ x ∂B.cube.law, x i ≠ t := by
  rw [B.cube_law]
  refine ae_restrict_of_ae ?_
  rw [ae_iff, volume_pi]
  simp only [not_not, ne_eq]
  exact Measure.pi_eval_preimage_null (fun _ => (volume : Measure ℝ)) (i := i) (measure_singleton t)

omit [Fintype I] in
lemma upper_axis (i : I) (t : ℝ) : UpperEvent {x : I → ℝ | -t ≤ x i} :=
  ⟨measurableSet_le measurable_const (measurable_pi_apply _),
    fun _ _ h hx => le_trans hx (h i)⟩

lemma axis_mono (i : I) : Monotone (B.axis i) :=
  fun _ _ h => B.cube.cut_mono (upper_axis ..) (upper_axis ..)
    (fun _ => le_trans (neg_le_neg h))

lemma axis_bot (i : I) {t} (ht : t ≤ 0) : B.axis i t = ⊥ := by
  rw [← B.cube.cut_empty]
  apply B.cube.cut_congr (upper_axis ..) .empty
  filter_upwards [B.ae_mem, B.ae_ne i 0] with x hx hne
  apply propext
  exact iff_false_intro (fun h => hne (le_antisymm (hx.2 i)
    (le_trans (neg_nonneg.mpr ht) h)))

lemma axis_top (i : I) {t} (ht : w i ≤ t) : B.axis i t = ⊤ := by
  rw [← B.cube.cut_univ]
  apply B.cube.cut_congr (upper_axis ..) .univ
  filter_upwards [B.ae_mem] with x hx
  exact propext (iff_true_intro ((neg_le_neg ht).trans (hx.1 i)))

@[simp] lemma axis_zero (i : I) : B.axis i 0 = ⊥ := B.axis_bot i le_rfl
@[simp] lemma axis_width (i : I) : B.axis i (w i) = ⊤ := B.axis_top i le_rfl

@[simp] lemma tests_nil : B.tests [] = 1 := rfl
@[simp] lemma tests_cons (p l) : B.tests (p::l) = B.test p * B.tests l := rfl
lemma tests_append (l r) : B.tests (l ++ r) = B.tests l * B.tests r := by simp [tests]

namespace Erosion

variable {B} {u : I → ℝ} {C : Box D u} {i : I} {a b : ℝ} (E : B.Erosion C i a b)

lemma mono : Monotone E.lift := OrderHomClass.monotone _

@[simp] lemma lift_le_lift {x y} : E.lift x ≤ E.lift y ↔ x ≤ y := by
  rw [← gap_eq_zero, E.gap_lift, gap_eq_zero]

lemma le_lift (x) : B.axis i a ≤ E.lift x :=
  E.bottom ▸ E.mono bot_le

lemma lift_le (x) : E.lift x ≤ B.axis i b :=
  E.top ▸ E.mono le_top

lemma rk_lift (x) : rk (E.lift x) = rk x + rk (B.axis i a) := by
  have h := E.gap_lift x ⊥
  rw [gap, E.bottom, inf_eq_right.mpr (E.le_lift x), gap, inf_bot_eq, rk_bot, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

lemma axis_ne (j : I) (h : j ≠ i) (t) :
    E.lift (C.axis j t) = (B.axis j t ⊓ B.axis i b) ⊔ B.axis i a := by
  classical
  simpa [axis, h] using E.cube (upper_axis j t)

lemma axis_self (t) :
    E.lift (C.axis i t) = (B.axis i (t+a) ⊓ B.axis i b) ⊔ B.axis i a := by
  classical
  have e (z : ℝ) : -(t+a) ≤ z - a ↔ -t ≤ z := by constructor <;> intro <;> linarith
  simpa only [axis, mem_ofPred_eq, Pi.sub_apply, Pi.single_eq_same, e]
    using E.cube (upper_axis i (t+a))

lemma axis_self' (t) (ht : t ∈ Icc 0 (b-a)) :
    E.lift (C.axis i t) = B.axis i (t+a) := by
  rw [E.axis_self,
    inf_eq_left.mpr (B.axis_mono i (le_sub_iff_add_le.mp ht.2)),
    sup_eq_left.mpr (B.axis_mono i (le_add_of_nonneg_left ht.1))]

lemma ker (p) :
    E.lift (C.ker p) = (B.test p).pre (B.axis i a) ⊓ B.axis i b := by
  rw [Box.ker, E.pre, E.bottom]

lemma img_tests (l x) :
    E.lift ((C.tests l).img x) = (B.tests l).img (E.lift x) ⊔ B.axis i a := by
  induction l with
  | nil => exact (sup_eq_left.mpr (E.le_lift x)).symm
  | cons p l ih =>
    simp only [tests_cons, RMap.mul_img, E.img, ih, RMap.img_sup]
    rw [sup_assoc, sup_eq_right.mpr ((B.test p).img_le _)]

lemma pre_tests (l x) :
    E.lift ((C.tests l).pre x) = (B.tests l).pre (E.lift x) ⊓ B.axis i b := by
  induction l generalizing x with
  | nil => exact (inf_eq_left.mpr (E.lift_le x)).symm
  | cons p l ih =>
    simp only [tests_cons, RMap.mul_pre, ih, E.pre, RMap.pre_inf]
    rw [inf_assoc, inf_eq_right.mpr ((B.tests l).le_pre _)]

end Erosion

end Box
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
