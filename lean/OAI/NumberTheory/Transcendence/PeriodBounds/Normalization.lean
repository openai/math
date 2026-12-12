module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Signal normalization
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

/-- `√(replica number) * k * √(log k)`, signal unit. -/
noncomputable def signal (k : ℝ) (n : ℕ) : ℝ :=
  (√2)^n * k * √(Real.log k)

lemma signal_pos {k : ℝ} (hk : 1 < k) (n : ℕ) : 0 < signal k n := by
  unfold signal
  have : 0 < Real.log k := Real.log_pos hk
  have : 0 < k := zero_lt_one.trans hk
  positivity

lemma signal_sq {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    signal k n ^ 2 = 2^n * k^2 * Real.log k := by
  rw [signal, mul_pow, Real.sq_sqrt (Real.log_nonneg hk), mul_pow,
      pow_right_comm, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma signal_succ (k : ℝ) (n : ℕ) : signal k (n+1) = √2 * signal k n := by
  simp only [signal, pow_succ', mul_assoc]

end OAI.NumberTheory.Transcendence.PeriodBounds
