module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A two-moment envelope for the kernel recurrence

Numerical input for the finite projection estimate, P1 calculus:transverse, mixed:polynomial.
In place of writing the binomial convolution and invoking probabilistic estimates,
bound the expected positive part by (mean + RMS)/2 throughout the induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

/-- Positive part upper bound from mean `m` and variance `v`. -/
def envelope (m v : ℝ) : ℝ := (m + √(m ^ 2 + v)) / 2

theorem envelope_zero (m : ℝ) :
    envelope m 0 = max m 0 := by
  unfold envelope
  rw [add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    linear_combination
  · rw [abs_of_nonpos h, max_eq_right h, add_neg_cancel, zero_div]

theorem envelope_bound {v : ℝ} (m : ℝ) (hv : 0 ≤ v) :
    envelope m v ≤ max m 0 + √v / 2 := by
  rw [← envelope_zero]
  unfold envelope
  rw [add_zero]
  have h : √(m ^ 2 + v) ≤ √(m ^ 2) + √v := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [add_sq, Real.sq_sqrt (sq_nonneg m), Real.sq_sqrt hv]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  linear_combination h / 2

private theorem rms {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (a b : ℝ) :
    p * a + (1 - p) * b ≤ √(p * a ^ 2 + (1 - p) * b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ p * (1 - p) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sq_nonneg _)
  linear_combination h

theorem envelope_step {p v : ℝ} (m : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hv : 0 ≤ v) :
    p * envelope m v + (1 - p) * envelope (m - 1) v ≤
      envelope (m - (1 - p)) (v + p * (1 - p)) := by
  have h := rms hp hq (√(m ^ 2 + v)) (√((m - 1) ^ 2 + v))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show p * (m ^ 2 + v) + (1 - p) * ((m - 1) ^ 2 + v) =
      (m - (1 - p)) ^ 2 + (v + p * (1 - p)) by linear_combination] at h
  unfold envelope
  linear_combination h / 2

end OAI.NumberTheory.Langlands.Transverse
