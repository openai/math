module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology
open ProbabilityTheory


abbrev gauss : Measure ℝ := gaussianReal 0 2

lemma gauss_neg : MeasurePreserving (fun x => -x) gauss gauss :=
  ⟨by fun_prop, by rw [gauss, gaussianReal_map_neg, neg_zero]⟩

lemma gauss_mean : ∫ x, x ∂gauss = 0 :=
  integral_id_gaussianReal

lemma gauss_sq : ∫ x, x^2 ∂gauss = 2 := by
  rw [← variance_of_integral_eq_zero (by fun_prop) gauss_mean,
    gauss, variance_fun_id_gaussianReal]
  norm_num

lemma gauss_intable_sq : Integrable (fun x => x^2) gauss := by
  by_contra h
  have := gauss_sq
  rw [integral_undef h] at this
  norm_num at this

lemma gauss_intable : Integrable (fun x => x) gauss :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gauss_abs : ∫ x, |x| ∂gauss ≤ 2 := calc
  _ ≤ ∫ x, 1 + x^2/2 ∂gauss :=
    integral_mono gauss_intable.abs ((integrable_const _).add (gauss_intable_sq.div_const _))
      (fun x => abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩)
  _ ≤ 2 := by
    rw [integral_add (integrable_const _) (gauss_intable_sq.div_const _),
      integral_div, gauss_sq]
    norm_num

lemma gauss_exp : ∫ x, exp (x^2/8) ∂gauss = √2 := by
  rw [gauss, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have heq (x : ℝ) : gaussianPDFReal 0 2 x • exp (x^2/8) =
      (√(2 * π * 2))⁻¹ * exp (-(1/8) * x^2) := by
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← exp_add]
    push_cast
    ring_nf
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  field_simp; ring

lemma gauss_intable_exp : Integrable (fun x => exp (x^2/8)) gauss := by
  by_contra h
  have := gauss_exp.symm.trans (integral_undef h)
  exact (by positivity : √(2:ℝ) ≠ 0) this

lemma sqrt_two_le : √(2:ℝ) ≤ 2 := by
  rw [sqrt_le_iff]
  norm_num

/-- Estimate an integral by splitting Gaussian bulk and tail. -/
lemma gauss_split {f : ℝ → ℝ} {s M ε : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε)
    (h : ∀ x, |f x| ≤ M) (h' : ∀ x, |x| ≤ s → |f x| ≤ ε) :
    |∫ x, f x ∂gauss| ≤ ε + M * exp (-(s^2/8)) * 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  apply abs_int_bound (fun x => ε + M * exp (-(s^2/8)) * exp (x^2/8))
    ((integrable_const _).add (gauss_intable_exp.const_mul _))
  · intro x
    by_cases hx : |x| ≤ s
    · exact (h' x hx).trans (le_add_of_nonneg_right (by positivity))
    · rw [mul_assoc, ← exp_add]
      exact (h x).trans (le_add_of_nonneg_of_le he (le_mul_of_one_le_right hM
        (one_le_exp_iff.mpr (by nlinarith [not_le.mp hx, sq_abs x]))))
  · rw [integral_add (integrable_const _) (gauss_intable_exp.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, gauss_exp]
    gcongr
    exact sqrt_two_le

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ}

lemma gauss_product_tail
    (hx : MeasurePreserving X μ gauss) (hy : MeasurePreserving Y μ gauss)
    {a : ℝ} (ha : 0 ≤ a) {f : α → ℝ}
    (h : ∀ w, |f w| ≤ 2 * (|X w| * |Y w|))
    (h' : ∀ w, |X w| ≤ a → f w = 0) :
    |∫ w, f w ∂μ| ≤ 128 * exp (-(a^2/16)) := by
  have ix : Integrable (fun w => exp (X w ^ 2 / 8)) μ :=
    hx.integrable_comp_of_integrable gauss_intable_exp
  have iy : Integrable (fun w => exp (Y w ^ 2 / 8)) μ :=
    hy.integrable_comp_of_integrable gauss_intable_exp
  apply abs_int_bound
    (fun w => 32 * exp (-(a^2/16)) * (exp (X w ^ 2 / 8) + exp (Y w ^ 2 / 8)))
    ((ix.add iy).const_mul _)
  · intro w
    by_cases hw : |X w| ≤ a
    · rw [h' w hw, abs_zero]; positivity
    let z := max (X w ^ 2) (Y w ^ 2)
    have ha' : a^2 ≤ z :=
      le_max_of_le_left (by nlinarith [not_le.mp hw, sq_abs (X w)])
    calc
      _ ≤ 2 * z := by
        apply (h w).trans
        have hx' : X w ^ 2 ≤ z := le_max_left ..
        have hy' : Y w ^ 2 ≤ z := le_max_right ..
        linarith only [sq_nonneg (|X w| - |Y w|), sq_abs (X w), sq_abs (Y w), hx', hy']
      _ ≤ 32 * exp (-(a^2/16)) * exp (z/8) := by
        rw [mul_assoc, ← exp_add]
        linarith only [ha', add_one_le_exp (-(a^2/16)+z/8)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold z
        rcases max_choice (X w ^ 2) (Y w ^ 2) with h|h
        · rw [h]; exact le_add_of_nonneg_right (by positivity)
        · rw [h]; exact le_add_of_nonneg_left (by positivity)
  · rw [integral_const_mul, integral_add ix iy,
      int_map hx (fun x => exp (x^2/8)) (by fun_prop),
      int_map hy (fun x => exp (x^2/8)) (by fun_prop), gauss_exp]
    calc
      _ ≤ 32 * exp (-(a^2/16)) * (2+2) := by gcongr <;> exact sqrt_two_le
      _ = _ := by ring

end

end OAI.NumberTheory.RankCircuits.Window
