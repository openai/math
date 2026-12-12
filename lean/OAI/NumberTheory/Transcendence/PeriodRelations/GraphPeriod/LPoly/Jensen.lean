module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LaurentPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-!
# Jensen for a linear polynomial

Use the UnitAddCircle parametrization.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly

open MeasureTheory Real

attribute [local instance] torusProb

private lemma arc (x : ℝ) : (toUnit x : ℂ) = circleMap 0 1 (2*π*x) := by
  rw [coe_toUnit_mk, circleMap]
  push_cast
  rw [zero_add, one_mul]
  congr 1; ring

private lemma average (f : ℂ → ℝ) :
    (∫ t, f (toUnit t)) = circleAverage f 0 1 := by
  rw [← AddCircle.integral_preimage 1 0 (fun t => f (toUnit t)), zero_add,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [arc]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (circleMap 0 1 x)) (by positivity),
    mul_zero, mul_one]
  rfl

private lemma integrable {f : ℂ → ℝ} (hm : Measurable f) (hf : CircleIntegrable f 0 1) :
    Integrable (fun t => f (toUnit t)) := by
  apply ((UnitAddCircle.measurePreserving_mk 0).integrable_comp
    (hm.comp (Units.continuous_val.comp continuous_toUnit).measurable).aestronglyMeasurable).mp
  change IntegrableOn (fun x : ℝ => f (toUnit x)) _
  rw [zero_add, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  simp only [arc]
  have h := IntervalIntegrable.comp_mul_left (c := 2*π) hf
  rwa [zero_div, div_self (by positivity)] at h

private lemma base (a : ℂ) :
    Integrable (fun t => log ‖(toUnit t : ℂ) + a‖) :=
  integrable (f := fun x => log ‖x+a‖) (by fun_prop)
    (by simpa using circleIntegrable_log_norm_sub_const (c := 0) (a := -a) 1)

public lemma torusNull : NullSingletonClass (volume : Measure UnitAddCircle) := by
  constructor
  intro x
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

public lemma ae_linear (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ t ∂volume, a + (toUnit t : ℂ)*b ≠ 0 := by
  by_cases hb : b = 0
  · subst b; simpa using h
  have := torusNull
  rw [ae_iff]
  apply Set.Subsingleton.measure_zero
  simp only [not_not]
  intro x hx y hy
  apply AddCircle.injective_toCircle one_ne_zero
  exact Subtype.ext (mul_right_cancel₀ hb (add_left_cancel (hx.trans hy.symm)))

private lemma ae_split (a b : ℂ) (hb : b ≠ 0) :
    (fun t => log ‖a + (toUnit t : ℂ)*b‖) =ᵐ[volume]
      (fun t => log ‖(toUnit t : ℂ) + a/b‖ + log ‖b‖) := by
  filter_upwards [ae_linear a b (.inr hb)] with t ht
  have he : a + (toUnit t : ℂ)*b = ((toUnit t : ℂ) + a/b) * b := by
    rw [add_mul, div_mul_cancel₀ _ hb, add_comm]
  rw [he] at ht ⊢
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul ht)) (norm_ne_zero_iff.mpr hb)]

public lemma log_linear_integrable (a b : ℂ) :
    Integrable (fun t => log ‖a + (toUnit t : ℂ)*b‖) := by
  by_cases hb : b = 0
  · simp [hb]
  · exact ((base _).add (integrable_const _)).congr (ae_split a b hb).symm

public lemma integral_log_linear (a b : ℂ) :
    (∫ t, log ‖a + (toUnit t : ℂ)*b‖) = log (max ‖a‖ ‖b‖) := by
  by_cases h : b = 0
  · simp [h]
  have hb := norm_pos_iff.mpr h
  rw [integral_congr_ae (ae_split a b h), integral_add (base _) (integrable_const _),
    integral_const, probReal_univ, one_smul, average (fun x => log ‖x + a/b‖),
    circleAverage_log_norm_add_const_eq_posLog, norm_div]
  have hp : 0 ≤ ‖a‖/‖b‖ := by positivity
  rcases le_total ‖a‖ ‖b‖ with ha|ha
  · have hz : log⁺ (‖a‖/‖b‖) = 0 := by
      rw [posLog_eq_zero_iff, abs_of_nonneg hp, div_le_one hb]; exact ha
    rw [hz, zero_add, max_eq_right ha]
  · have hone : 1 ≤ |‖a‖/‖b‖| := by rw [abs_of_nonneg hp, one_le_div hb]; exact ha
    rw [posLog_eq_log hone, log_div (hb.trans_le ha).ne' hb.ne', sub_add_cancel, max_eq_left ha]

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.LPoly
