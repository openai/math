module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cert
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Verification of certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open MeasureTheory Geo

variable {n : ℕ} {f : BoxSpace n → ℝ} {τ : MapBox n}

lemma measurable_box : MeasurableSet (@box n) := open_box.measurableSet

lemma Param.integrable (h : Param τ) :
    IntegrableOn f (τ '' box) ↔ IntegrableOn (pulling f τ) box :=
  integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurable_box
    (fun x hx => (h.1 x hx).hasFDerivAt.hasFDerivWithinAt) h.2 f

lemma Param.integral (h : Param τ) :
    (∫ x in τ '' box, f x) = ∫ x in box, pulling f τ x :=
  integral_image_eq_integral_abs_det_fderiv_smul volume measurable_box
    (fun x hx => (h.1 x hx).hasFDerivAt.hasFDerivWithinAt) h.2 f

lemma Pole.not_integrable (h : Pole f) : ¬ IntegrableOn f box := by
  rintro hf
  obtain ⟨i, h⟩ := h
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
  let e : BoxSpace (n+1) ≃ᵐ ℝ × BoxSpace n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let g := box.indicator f ∘ e.symm
  have hg : Integrable g (volume.prod volume) := by
    have hi := (integrable_indicator_iff measurable_box).mpr hf
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ i
    exact ((he.symm e).integrable_comp hi.aestronglyMeasurable).mpr hi
  obtain ⟨y, hy, hg'⟩ :=
    (Measure.dense_of_ae hg.prod_left_ae).inter_open_nonempty box open_box ne_box
  let x t := e.symm (t, y)
  have head (t) : x t i = t := congrArg Prod.fst (e.apply_symm_apply (t, y))
  have body (t k) : x t (i.succAbove k) = y k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (t, y))) k
  change Integrable (fun t => box.indicator f (x t)) at hg'
  have hx (t) (ht : t ∈ Ioo 0 1) : x t ∈ box := by
    refine mem_box.mpr fun j => ?_
    cases j using i.succAboveCases
    · rwa [head]
    · rw [body]; exact mem_box.mp hy _
  obtain ⟨c, hc, hc'⟩ := h _ (hx (1/2) (by norm_num))
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Integrable.mono (hg'.div_const c).integrableOn (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1),
      abs_div, abs_of_pos hc, indicator_of_mem (hx t ht), le_div_iff₀ hc,
      ← div_eq_inv_mul]
    nth_rw 1 [← head t]
    refine hc' _ (hx t ht) ?_
    intro j
    cases j using i.succAboveCases
    · exact fun h => (h rfl).elim
    · simp [body]
  simp [intervalIntegrable_inv_iff] at hinv

lemma Fail.not_integrable (h : Fail f τ) : ¬ Integrable f :=
  fun hf => h.2.not_integrable (h.1.integrable.mp hf.integrableOn)

lemma Leaf.integrable {l : Leaf n} (h : l.valid) : IntegrableOn l.val box :=
  ((Leaf.cont h).integrableOn_compact compact_tile).mono_set box_tile

def Leaf.integral (l : Leaf n) : ℝ := ∫ x in box, l.val x

variable [SA.QE]

lemma ae_of_dense {s : Set (BoxSpace n)} (hs : SA ∅ (fun x => x ∈ s)) (hd : Dense s) :
    ∀ᵐ x ∂volume, x ∈ s := by
  apply ae_iff.mpr
  exact (hs.not.qf_empty (algebraMap ℚ ℝ)).volume_zero_of_interior_empty
    (algebraMap ℚ ℝ).injective hd.interior_compl

lemma Pass.sound {ι : Type} [Fintype ι] {t : ι → MapBox n} {l : ι → Leaf n}
    (h : Pass f t l) (sa : ∀ i, SA ∅ (t i)) :
    Integrable f ∧ (∫ x, f x) = ∑ i, (l i).integral := by
  let s i := t i '' box
  have hs (i) : SA ∅ (fun x => x ∈ s i) := by simp only [s, mem_image]; sadef
  have hm (i) : MeasurableSet (s i) := (hs i).qf.measurableSet
  have hf (i) : IntegrableOn f (s i) :=
    (h.1 i).1.integrable.mpr
      ((integrableOn_congr_fun (h.1 i).2.2 measurable_box).mpr
        (Leaf.integrable (h.1 i).2.1))
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_of_dense (s := ⋃ i, s i)
    (by simp only [mem_iUnion]; sadef) h.2.2)]
  refine ⟨integrableOn_finite_iUnion.mpr hf, ?_⟩
  rw [integral_iUnion_fintype hm h.2.1 hf]
  exact Finset.sum_congr rfl fun i _ =>
    (h.1 i).1.integral.trans (setIntegral_congr_fun measurable_box (h.1 i).2.2)

/-- The non-effective API for the rectilinearization of integration.
Relative to real quantifier elimination. -/
theorem cube_expression (hf : SA ∅ f) (hi : Integrable f) :
    ∃ (k : ℕ) (l : Fin k → Leaf n), (∀ i, SA ∅ (l i).y) ∧ (∀ i, (l i).valid) ∧
      (∫ x, f x) = ∑ i, (l i).integral := by
  rcases certificates hf with ⟨k, t, l, ht, hl, h⟩ | ⟨τ, _, h⟩
  · exact ⟨k, l, hl, (fun i => (h.1 i).2.1), (h.sound ht).2⟩
  · exact (h.not_integrable hi).elim

end OAI.NumberTheory.Transcendence.Rect
