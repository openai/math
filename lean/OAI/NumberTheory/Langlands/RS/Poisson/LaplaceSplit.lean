module

public import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace transform splitting under additive Poisson symmetry
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open MeasureTheory Filter Set Complex

namespace Poisson

open Analysis.Langlands

/-- Eventual right-half-plane Laplace integrability. -/
abbrev Far (f : ℝ → ℂ) := ∀ᶠ s in comap re atTop, LaplaceIntegrable f s

variable {f g : ℝ → ℂ} {c a b : ℂ}

/-- Symmetry with two polar terms. -/
def Symmetry (f g : ℝ → ℂ) (c a b : ℂ) : Prop :=
  ∀ t, f t + exp (c * t) * a = exp (-t) * (g (-t) + exp (c * t) * b)

lemma Symmetry.dual (h : Symmetry f g c a b) : Symmetry g f (-c) b a := by
  intro t
  rw [neg_mul, ← mul_neg, ← ofReal_neg]
  rw [h, neg_neg, ← mul_assoc, ← exp_add]
  simp

def tail (f : ℝ → ℂ) : ℝ → ℂ := (Ioi 0).indicator f

lemma tail_integrable (h : Far f) (s : ℂ) : LaplaceIntegrable (tail f) s := by
  have hreal : ∀ᶠ t : ℝ in atTop, LaplaceIntegrable f t :=
    (show Tendsto ofReal atTop (comap re atTop) from
      tendsto_comap_iff.mpr (by simp only [Function.comp_def, ofReal_re]; exact tendsto_id)).eventually h
  obtain ⟨t,ht,hle⟩ := (hreal.and (eventually_ge_atTop s.re)).exists
  have ce : Continuous (fun x : ℝ => exp (s * x)) := by fun_prop
  refine ht.integrable.mono (ce.aestronglyMeasurable.smul
    (ht.aestronglyMeasurable.indicator measurableSet_Ioi)) (.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi 0
  · rw [tail, indicator_of_mem hx]
    simpa [norm_exp] using
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle
        (le_of_lt hx))) (norm_nonneg (f x))
  · rw [tail, indicator_of_notMem hx, smul_zero, norm_zero]
    exact norm_nonneg _

private def polar (c a : ℂ) : ℝ → ℂ :=
  (Iic 0).indicator (fun t => exp (c * t) * a)

private lemma polar_integral (s : ℂ) (h : 0 < (s+c).re) :
    LaplaceIntegrable (polar c a) s ∧ laplace (polar c a) s = a / (s+c) := by
  have e : (fun x : ℝ => exp (s * x) • polar c a x) =
      (Iic 0).indicator (fun x : ℝ => exp ((s+c)*x) * a) := by
    funext x
    by_cases hx : x ∈ Iic 0
    · rw [polar, indicator_of_mem hx, indicator_of_mem hx, add_mul, exp_add, smul_eq_mul, mul_assoc]
    · rw [polar, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  rw [LaplaceIntegrable, laplace_eq_integral, e, integrable_indicator_iff measurableSet_Iic,
    integral_indicator measurableSet_Iic]
  refine ⟨(integrableOn_exp_mul_complex_Iic h 0).mul_const _, ?_⟩
  rw [integral_mul_const, integral_exp_mul_complex_Iic h]
  simp [div_eq_mul_inv, mul_comm]

lemma laplace_split (hf : Far f) (hg : Far g) (h : Symmetry f g c a b)
    (s : ℂ) (hs : 1 < (s+c).re) :
    laplace f s = laplace (tail f) s + laplace (tail g) (1-s) +
      b / (s+(c-1)) - a / (s+c) := by
  let refl (t : ℝ) := exp (-1 * t) • tail g (-t)
  have ae : f =ᵐ[volume] fun t =>
      tail f t + refl t + polar (c-1) b t - polar c a t := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
    dsimp only [refl, tail, polar]
    rcases lt_or_gt_of_ne ht with ht|ht
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from not_lt.mpr ht.le),
        indicator_of_mem (show -t ∈ Ioi 0 from neg_pos.mpr ht),
        indicator_of_mem (show t ∈ Iic 0 from ht.le),
        indicator_of_mem (show t ∈ Iic 0 from ht.le)]
      rw [zero_add, smul_eq_mul, neg_one_mul, show (c-1)*t = -(t:ℂ) + c*t by ring, exp_add,
        mul_assoc, ← mul_add, ← h, add_sub_cancel_right]
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
        indicator_of_notMem (show -t ∉ Ioi 0 from not_lt.mpr (neg_nonpos.mpr ht.le)),
        indicator_of_notMem (show t ∉ Iic 0 from not_le.mpr ht),
        indicator_of_notMem (show t ∉ Iic 0 from not_le.mpr ht), smul_zero]
      simp
  obtain ⟨pa, ea⟩ := polar_integral (a := a) (c := c) s (zero_lt_one.trans hs)
  obtain ⟨pb, eb⟩ := polar_integral (a := b) (c := c-1) s
    (by rw [← add_sub_assoc, sub_re, one_re]; linarith)
  have ft := tail_integrable hf s
  have gt : LaplaceIntegrable refl s :=
    (laplaceIntegrable_exp_smul (f := fun t => tail g (-t))).mpr
      (laplaceIntegrable_comp_neg.mpr (tail_integrable hg _))
  have ge : laplace refl s = laplace (tail g) (1-s) := by
    rw [laplace_exp_smul (fun t => tail g (-t)), laplace_comp_neg]
    congr 1
    ring
  rw [laplace_congr_ae ae, laplace_sub ((ft.add gt).add pb) pa,
    laplace_add (ft.add gt) pb, laplace_add ft gt, ge, ea, eb]

end Poisson

end OAI.NumberTheory.Langlands.RS
