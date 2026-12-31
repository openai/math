module

public import OAI.Probability.Langlands.Call
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentiating calls
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open Real _root_.MeasureTheory Set


lemma integral_exp_hinge {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    (∫ t, exp t * max (x-(a*t+b)) 0) = (a * exp (-b / a)) * exp (a⁻¹ * x) := by
  let z := -b/a + a⁻¹*x
  rw [← integral_sub_left_eq_self _ volume z]
  have gamma : (∫ t in Ioi (0:ℝ), exp (-t) * t) = 1 := by
    have h := Gamma_eq_integral (s := 1+1) (by norm_num)
    rw [Gamma_add_one (by norm_num), Gamma_one, add_sub_cancel_right] at h
    simpa using h.symm
  calc
    _ = ∫ t, (Ioi (0:ℝ)).indicator (fun u => (a * exp z) * (exp (-u) * u)) t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [show x - (a * (z - t) + b) = a * t by unfold z; field_simp; ring]
      rcases lt_or_ge 0 t with ht|ht
      · rw [indicator_of_mem (mem_Ioi.mpr ht), max_eq_left (mul_nonneg ha.le ht.le),
          sub_eq_add_neg, exp_add]
        ring
      · rw [indicator_of_notMem (show t ∉ Ioi 0 from not_lt.mpr ht),
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le ht), mul_zero]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, gamma, mul_one]
      rw [mul_assoc, ← exp_add]

lemma call_exp_integral {μ : Measure ℝ} [SFinite μ] {a : ℝ} (ha : 0 < a) (b : ℝ)
    (h : Integrable (fun x => exp (a⁻¹ * x)) μ) :
    (Integrable fun t => exp t * callPayoff μ (a*t+b)) ∧
      (∫ t, exp t * callPayoff μ (a*t+b)) =
        (a * exp (-b/a)) * ∫ x, exp (a⁻¹ * x) ∂μ := by
  let f (x t : ℝ) := exp t * max (x-(a*t+b)) 0
  have p (x t) : 0 ≤ f x t := mul_nonneg (exp_pos _).le (le_max_right ..)
  have e x : (∫ t, f x t) = _ := integral_exp_hinge ha b x
  have i : Integrable (Function.uncurry f) (μ.prod volume) := by
    rw [integrable_prod_iff (by unfold Function.uncurry f; fun_prop)]
    constructor
    · filter_upwards with x
      change Integrable (f x)
      by_contra n
      have z := integral_undef n
      rw [e] at z
      exact (mul_pos (mul_pos ha (exp_pos _)) (exp_pos _)).ne' z
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (p _ _), e]
      exact h.const_mul _
  have et (t) : exp t * callPayoff μ (a*t+b) = ∫ x, f x t ∂μ :=
    (integral_const_mul _ _).symm
  simp_rw [et]
  refine ⟨i.integral_prod_right, ?_⟩
  rw [← integral_integral_swap i]
  simp_rw [e, integral_const_mul]

end OAI.Probability.Langlands
