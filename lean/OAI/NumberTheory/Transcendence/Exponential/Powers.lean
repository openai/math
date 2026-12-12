module

public import OAI.NumberTheory.Transcendence.Proofs.ExponentialPowers

/-! # Transcendence of powers of e and two -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

theorem transcendental_e_pow_e_and_two_pow_e : ExpExp :=
  OAI.NumberTheory.Transcendence.Exponential.ExpExp.assembled

theorem transcendental_e_pow_e_mul_two_pow_e (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    Transcendental ℚ ((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) :=
  ExpExpProduct.assembled m n h

theorem transcendental_e_pow_e : Transcendental ℚ (Real.exp 1 ^ Real.exp 1) :=
  ExpExp.assembled.1

theorem exp_exp_transcendental : Transcendental ℚ (Real.exp (Real.exp 1)) := by
  simpa only [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] using
    transcendental_e_pow_e

theorem transcendental_two_pow_e : Transcendental ℚ ((2 : ℝ) ^ Real.exp 1) :=
  ExpExp.assembled.2

end OAI.NumberTheory.Transcendence.Exponential
