module

import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT

/-!
# Apodizing polynomials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Polynomial Finset

/-- Window starting with L coefficients all 1, smoothed k times over m terms. -/
def mask (L m : ℕ) : ℕ → ℂ[X]
  | 0 => ∑ i ∈ range L, X ^ i
  | k+1 => C (m:ℂ)⁻¹ * (∑ i ∈ range m, mask L m k * X ^ i)

variable {L m : ℕ}

lemma m_zero (j) : (mask L m 0).coeff j = if j < L then 1 else 0 := by
  simp [mask, finsetSum_coeff, coeff_X_pow]

lemma m_succ (k j) :
    (mask L m (k+1)).coeff j =
      (m:ℂ)⁻¹ * (∑ i ∈ range m, if i ≤ j then (mask L m k).coeff (j-i) else 0) := by
  simp [mask, finsetSum_coeff, coeff_mul_X_pow']

lemma m_center (hm : 0 < m) (k j) (h : (m-1)*k ≤ j) (hj : j < L) :
    (mask L m k).coeff j = 1 := by
  induction k generalizing j with
  | zero => simp [m_zero, hj]
  | succ k ih =>
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Nat.mul_succ] at h
    rw [m_succ, sum_congr rfl (g := fun _ => 1)]
    · simp [hm']
    · intro i hi
      replace hi := mem_range.mp hi
      rw [ite_eq_left (by omega), ih _ (by omega) (by omega)]

lemma m_end (k j) (h : L+(m-1)*k ≤ j) :
    (mask L m k).coeff j = 0 := by
  induction k generalizing j with
  | zero => rw [m_zero, ite_eq_right (by omega)]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [m_succ, sum_eq_zero, mul_zero]
    intro i hi
    replace hi := mem_range.mp hi
    rw [ih _ (by omega), ite_self]

lemma m_norm (hm : 0 < m) (k j) :
    ‖(mask L m k).coeff j‖ ≤ 1 := by
  induction k generalizing j with
  | zero => rw [m_zero]; split <;> simp
  | succ k ih =>
    rw [m_succ, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
    intro i _
    split
    · exact ih _
    · simp

def pane (L m k) (θ : ℂ) := (mask L m k).comp (C θ⁻¹ * X)
lemma pane_coeff (k θ j) :
    (pane L m k θ).coeff j = (mask L m k).coeff j * θ⁻¹ ^ j := by
  unfold pane
  generalize mask L m k = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial i a =>
    rw [coeff_monomial, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
    split
    · subst j; rfl
    · simp

variable {r : ℝ}

lemma far_avg (hm : 0 < m) (w : ℂ) (hw : ‖w‖ ≤ Real.exp r)
    (h : 900 / m ≤ ‖w-1‖) (hr : m*r ≤ 1/1000) :
    ‖(m:ℂ)⁻¹ * ∑ i ∈ range m, w ^ i‖ ≤ Real.exp (-3) := by
  have hne : 0 < ‖w-1‖ := lt_of_lt_of_le (by positivity) h
  rw [geom_sum_eq (sub_ne_zero.mp (norm_pos_iff.mp hne)), norm_mul, norm_div, norm_inv,
    Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), div_le_iff₀ hne]
  calc
    _ ≤ ‖w^m‖ + ‖(1:ℂ)‖ := norm_sub_le ..
    _ ≤ Real.exp 1 + 1 := by
      rw [norm_one, norm_pow]
      grw [hw, ← Real.exp_nat_mul, hr, show (1:ℝ)/1000 ≤ 1 by norm_num]
    _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    _ ≤ Real.exp (-3) * 900 := by
      rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
      have e : Real.exp 3 ≤ 27 := by
        convert! (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by
          linarith [Real.exp_one_lt_d9]) 3) using 1 <;> norm_num [← Real.exp_nat_mul]
      linarith
    _ ≤ _ := by
      rw [mul_comm (m:ℝ), mul_assoc]
      grw [← h]
      field_simp; exact le_rfl

lemma far_mask (L) (hm : 0 < m) (w : ℂ) (hw : ‖w‖ ≤ Real.exp r)
    (h : 900 / m ≤ ‖w-1‖) (hr : m*r ≤ 1/1000) (hr0 : 0 ≤ r) (k : ℕ) :
    ‖(mask L m k).eval w‖ ≤ L * Real.exp (L*r + k*(-3)) := by
  induction k with
  | zero =>
    simp only [mask, eval_finsetSum, eval_pow, eval_X, Nat.cast_zero, zero_mul, add_zero]
    refine (norm_sum_le_of_le _ (n := fun _ => Real.exp (L*r)) ?_).trans (by simp)
    intro i hi
    grw [norm_pow, hw, ← Real.exp_nat_mul, (mem_range.mp hi).le]
  | succ k ih =>
    rw [mask, ← mul_sum, eval_mul, eval_C, eval_mul, mul_left_comm, norm_mul, eval_finsetSum]
    simp_rw [eval_pow, eval_X]
    grw [far_avg hm w hw h hr, ih, mul_assoc, ← Real.exp_add]
    push_cast
    exact le_of_eq (by ring_nf)

lemma rim {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u-z‖ = r) :
    ‖u‖ ≤ Real.exp r :=
  calc
    ‖u‖ ≤ ‖u-z‖ + ‖z‖ := norm_le_norm_sub_add ..
    _ ≤ _ := by rw [hu,hz]; exact Real.add_one_le_exp _

lemma jet_norm (z : ℂ) (hz : ‖z‖ = 1) (b : ℝ) (i j : ℕ) :
    ‖(taylor z (X^i)).coeff j‖ ≤ Real.exp (i * Real.exp (-b) + j*b) := by
  rw [Real.exp_add]
  refine cauchyAt _ _ _ _ _ fun u hu => ?_
  rw [eval_pow, eval_X, norm_pow]
  grw [rim hz hu, ← Real.exp_nat_mul]
lemma far_pane (L k) (hm : 0 < m) {z θ : ℂ} (hz : ‖z‖ = 1) (ht : ‖θ‖ = 1)
    (h : 980 / m ≤ ‖z-θ‖) {b : ℝ} (hr : m * Real.exp (-b) ≤ 1/1000) (j) :
    ‖(taylor z (pane L m k θ)).coeff j‖ ≤
      L * Real.exp (L*Real.exp (-b) + k*(-3) + j*b) := by
  rw [Real.exp_add, ← mul_assoc]
  refine cauchyAt _ _ _ _ _ fun u hu => ?_
  rw [pane, eval_comp, eval_mul, eval_X, eval_C]
  apply far_mask L hm _ _ _ hr (Real.exp_pos _).le
  · simpa [ht] using rim hz hu
  · have e := dist_triangle z u θ
    rw [dist_comm z u] at e
    simp only [dist_eq_norm, hu] at e
    have ne : θ ≠ 0 := by simp [← norm_ne_zero_iff, ht]
    rw [show θ⁻¹ * u - 1 = θ⁻¹ * (u-θ) by field_simp, norm_mul, norm_inv, ht,
      inv_one, one_mul]
    replace e := h.trans e
    field_simp at e ⊢
    linarith

end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
