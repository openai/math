module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalZeta
public import OAI.NumberTheory.Langlands.ClassBorel
import OAI.Analysis.Langlands.MellinIntegral
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tail integrals and polar integrals
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands

open _root_.MeasureTheory Filter Set

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

@[expose] def cut (t : ℝ) : ℂ := if t < 0 then 0 else if 0 < t then 1 else 1/2

@[fun_prop] theorem measurable_cut : Measurable cut := by
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem cut_add (t : ℝ) : cut t + cut (-t) = 1 := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [cut, h, not_lt.mpr h.le]
  · norm_num [cut]
  · simp [cut, h, not_lt.mpr h.le]

theorem norm_cut (t : ℝ) : ‖cut t‖ ≤ 1 := by
  unfold cut; split_ifs <;> norm_num

@[expose] def height (x : IdeleClass F) : ℝ := (IdeleClass.time F x).toAdd

@[fun_prop] theorem continuous_height : Continuous (height (F := F)) :=
  (IdeleClass.time F).continuous

theorem height_inv (x : IdeleClass F) : height x⁻¹ = -height x := by
  rw [height, map_inv]; rfl

@[expose] def large (f : Adele F → ℂ) (s : ℂ) (x : Idele F) : ℂ :=
  cut (-height (IdeleClass.mk F x)) * χ.integrand f s x

@[expose] def tail (μ : Measure (Idele F)) (f : Adele F → ℂ) (s : ℂ) : ℂ :=
  ∫ x, χ.large f s x ∂μ

variable {μ : Measure (Idele F)} {f : Adele F → ℂ}

theorem measurable_large (hf : Continuous f) (s : ℂ) : Measurable (χ.large f s) :=
  (measurable_cut.comp ((continuous_height.comp (map_continuous _)).neg.measurable)).mul
    (χ.continuous_integrand hf s).measurable

private theorem norm_large {s t : ℂ} (h : s.re ≤ t.re) (x : Idele F) :
    ‖χ.large f s x‖ ≤ ‖χ.integrand f t x‖ := by
  unfold large
  by_cases hx : 0 < height (IdeleClass.mk F x)
  · simp [cut, hx]
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_cut _)).trans ?_
  rw [integrand, integrand, norm_mul, norm_mul, norm_twistVal, norm_twistVal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonpos_right (by linarith) (not_lt.mp hx)

private theorem exists_bigger (r : ℝ) : ∃ t : ℂ, r ≤ t.re ∧ 1 < t.re + χ.exponent :=
  ⟨((max r (2-χ.exponent) : ℝ) : ℂ), le_max_left _ _, by
    rw [Complex.ofReal_re]; linarith [le_max_right r (2-χ.exponent)]⟩

theorem GoodTest.integrable_large (hf : GoodTest μ f) (s : ℂ) :
    Integrable (χ.large f s) μ := by
  obtain ⟨t,hst,ht⟩ := χ.exists_bigger s.re
  exact (hf.integrable χ ht).mono (χ.measurable_large hf.continuous s).aestronglyMeasurable
    (Eventually.of_forall (χ.norm_large hst))

theorem GoodTest.bound_tail (hf : GoodTest μ f) (r : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ≤ r → ‖χ.tail μ f s‖ ≤ C := by
  obtain ⟨t,hrt,ht⟩ := χ.exists_bigger r
  refine ⟨_,fun s hs ↦ norm_integral_le_of_norm_le (hf.integrable χ ht).norm
    (Eventually.of_forall (χ.norm_large (hs.trans hrt)))⟩

theorem GoodTest.analyticAt_tail (hf : GoodTest μ f) (s : ℂ) :
    AnalyticAt ℂ (χ.tail μ f) s := by
  unfold tail
  refine analyticAt_expIntegral (fun x ↦ -height (IdeleClass.mk F x)) ?_
    (Eventually.of_forall (hf.integrable_large χ))
  intro w x
  simp only [large, integrand, twistVal_time, smul_eq_mul, height, Complex.ofReal_neg,
    neg_mul, zero_mul, neg_zero, Complex.exp_zero]
  rw [mul_comm w]
  ring

variable (q : Measure (IdeleClass F)) [q.IsHaarMeasure]

open scoped NNReal

theorem exists_heightScale :
    ∃ c : ℝ≥0, 0 < c ∧ q.map height = c • volume := by
  let : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
  have : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)
  have hc := Measure.isHaarMeasure_map q (IdeleClass.time F).toMonoidHom
    (IdeleClass.time F).continuous (fun t ↦ ⟨_, IdeleClass.time_sectionTime F t⟩)
    (isProperMap_iff_tendsto_cocompact.mp (IdeleClass.isProperMap_time F)).2
  have : (q.map height).IsAddHaarMeasure := by
    obtain @⟨fin, ⟨inv⟩, pos⟩ := hc
    exact @Measure.IsAddHaarMeasure.mk ℝ _ _ _ _ fin ⟨inv⟩ pos
  exact ⟨_,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, Measure.isAddLeftInvariant_eq_smul _ _⟩

private theorem cut_exp {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ cut t * Complex.exp (-s*t)) ∧
      (∫ t : ℝ, cut t * Complex.exp (-s*t)) = s⁻¹ := by
  have he : (fun t : ℝ ↦ cut t * Complex.exp (-s*t)) =ᵐ[volume]
      (Ioi 0).indicator (fun t : ℝ ↦ Complex.exp (-s*t)) := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
    rcases ht.lt_or_gt with h | h <;> simp [cut, indicator, h, not_lt.mpr h.le]
  have h : (-s).re < 0 := by simpa
  rw [integrable_congr he, integral_congr_ae he, integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi h, integrable_indicator_iff measurableSet_Ioi]
  exact ⟨integrableOn_exp_mul_complex_Ioi h _, by simp⟩

@[expose] def polar (s : ℂ) (x : IdeleClass F) : ℂ :=
  cut (height x) * χ.twistVal s x

theorem measurable_polar (s : ℂ) : Measurable (χ.polar s) :=
  (measurable_cut.comp continuous_height.measurable).mul (χ.continuous_twistVal s).measurable

theorem integrable_polar {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    Integrable (χ.polar s) q := by
  obtain ⟨c,-,hc⟩ := exists_heightScale q
  have h : Integrable (fun t ↦ cut t * Complex.exp (-(s+χ.param)*t)) (q.map height) := by
    rw [hc]
    exact (cut_exp (s := s+χ.param) hs).1.smul_measure_nnreal
  refine (h.comp_measurable continuous_height.measurable).mono
    (χ.measurable_polar s).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [polar, Function.comp_apply, norm_mul, norm_mul, norm_twistVal, Complex.norm_exp]
  simp [height, re_param]

private theorem integral_polar_zero (h : ¬ χ.IsNormPow) (s : ℂ) :
    (∫ x, χ.polar s x ∂q) = 0 := by
  by_contra hz
  refine h ((χ.isNormPow_iff_modOne).mpr fun x hx ↦ ?_)
  have hx' := (IdeleClass.mem_modOne_iff_time F x).mp hx
  have he (y) : χ.polar s (x*y) = χ x * χ.polar s y := by
    rw [polar, twistVal_mul, twistVal_time, polar, height, map_mul, hx']
    simp [height, mul_left_comm]
  have hi := integral_mul_left_eq_self (μ := q) (χ.polar s) x
  simp_rw [he, integral_const_mul] at hi
  change χ x = 1
  exact Units.ext (mul_right_cancel₀ hz (hi.trans (one_mul _).symm))

open Classical in
@[expose] def poleCoeff (c : ℂ) : ℂ := if χ.IsNormPow then c else 0

@[simp] theorem poleCoeff_inv (c : ℂ) : χ⁻¹.poleCoeff c = χ.poleCoeff c := by
  classical
  unfold poleCoeff; exact if_congr isNormPow_inv rfl rfl

theorem integral_polar {c : ℝ≥0} (hc : q.map height = c • volume)
    {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    (∫ x, χ.polar s x ∂q) = χ.poleCoeff c / (s + χ.param) := by
  rw [poleCoeff]; split_ifs with h
  · let g (t : ℝ) := cut t * Complex.exp (-(s+χ.param)*t)
    have he (x) : χ.polar s x = g (height x) := by
      rw [polar, twistVal]
      nth_rw 1 [(χ.isNormPow_iff).mp h]
      unfold g
      rw [← normPow_add, coe_normPow, add_comm χ.param, height, IdeleClass.time_apply,
        negLogEquiv_apply]
      rw [toAdd_ofAdd, Complex.ofReal_neg, neg_mul_neg]
    have hg : Measurable g := measurable_cut.mul (Continuous.measurable (by fun_prop))
    rw [funext he, ← integral_map continuous_height.measurable.aemeasurable
      hg.aestronglyMeasurable, hc, integral_smul_nnreal_measure, (cut_exp (s := s+χ.param) hs).2]
    simp [NNReal.smul_def, div_eq_mul_inv]
  · rw [zero_div]; exact integral_polar_zero χ q h s

end OAI.NumberTheory.Langlands.HeckeChar
