module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime

/-!
# Numerical bookkeeping for chime collision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Real
variable {ι : Type} {N P : ℕ} {rep : ι → Fin N → Fin N}
namespace Chime.Size

open Optimization.Langlands

variable (s : Chime.Size P rep)
include s

lemma largeR : (100:ℝ) ≤ P := by exact_mod_cast s.large
lemma pos : (0:ℝ) < P := lt_of_lt_of_le (by norm_num) s.largeR
lemma one : (1:ℝ) ≤ P := le_trans (by norm_num) s.largeR

lemma ne_zero : NeZero N := ⟨by rw [s.count]; positivity⟩
lemma horizon : 1 ≤ Thermal.horizon P := one_le_pow₀ s.one

lemma count_le : (N:ℝ) ≤ exp (Thermal.horizon P) := by
  rw [s.count, Nat.cast_pow, Nat.cast_ofNat]
  have : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply le_trans (pow_le_pow_left₀ (by norm_num) this _)
  rw [← exp_nat_mul, mul_one, Nat.cast_pow]
  exact exp_le_exp.mpr (pow_le_pow_right₀ s.one (by decide : 40 ≤ 1010))

lemma slack_pos : 0 < slack P := by have := s.horizon; unfold slack; positivity

lemma slack_le : slack P ≤ 1/100 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [s.horizon])

lemma slack_sq : slack P ^ 2 ≤ slack P := by nlinarith [s.slack_pos, s.slack_le]

lemma slack_tol : 2 * slack P ≤ Thermal.tol P := by
  have := s.pos
  have := s.horizon
  rw [Chime.slack, Thermal.tol, ← mul_div_assoc, div_le_div_iff₀] <;> try positivity
  have : (P:ℝ)^1000 ≤ Thermal.horizon P := pow_le_pow_right₀ s.one (by decide)
  linarith

lemma gap_lower {d : ℝ} (h : 1 - slack P ≤ d) :
    1 - Thermal.tol P ≤ d^2 := by
  nlinarith [s.slack_tol, sq_nonneg (d-1)]

lemma gap_upper {d : ℝ} (z : 0 ≤ d) (h : d ≤ 1 + slack P) :
    d^2 < 2 := by nlinarith [s.slack_le]

lemma frac_pos : 0 < 1 - slack P := by linarith [s.slack_le]

lemma coeff_hi {d : ℝ} (z : 0 ≤ d) (h : d ≤ 1 + slack P) :
    ((1 - slack P)⁻¹)^2 * d^2 / 2 < 1/2 + 10 * slack P := by
  have := s.frac_pos
  have h' := pow_le_pow_left₀ z h 2
  rw [inv_pow, inv_mul_eq_div, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ (by positivity)]
  nlinarith [s.slack_le, s.slack_pos, pow_nonneg s.slack_pos.le 3]

lemma coeff_lo {d : ℝ} (h : d^2 ≤ (slack P^2)^2) :
    ((slack P)⁻¹)^2 * d^2 / 2 < 1 := by
  have := s.slack_pos
  have : d^2 ≤ slack P^2 := h.trans (pow_le_pow_left₀ (by positivity) s.slack_sq 2)
  rw [inv_pow, inv_mul_eq_div, div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ (by positivity)]
  nlinarith

lemma horizon_mul : 100 * slack P * Thermal.horizon P = 1 := by
  have := s.horizon
  unfold slack
  field_simp

lemma hi {b S : ℝ} (hb : b ≤ Thermal.horizon P)
    (hs : S ≤ exp (P / 4) * exp ((1/2 + 10 * slack P) * b)) :
    ((1 - slack P) * exp (1 / (1 - slack P)) * S) ≤ exp (b/2 + P/2) := by
  have z := s.frac_pos
  have h : 1 / (1 - slack P) ≤ 2 := (div_le_iff₀ z).mpr (by linarith [s.slack_le])
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_assoc]
  apply le_trans (mul_le_of_le_one_left (by positivity) (by linarith [s.slack_pos]))
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  nlinarith [s.horizon_mul, s.largeR, s.slack_pos]

lemma lo {b S : ℝ} (hb : b ≤ Thermal.horizon P)
    (hs : S ≤ exp (Thermal.horizon P) * exp b) :
    slack P * exp (-1 / slack P) * S ≤ 1 := by
  have z := s.slack_pos
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_assoc]
  apply le_trans (mul_le_of_le_one_left (by positivity) (by linarith [s.slack_le]))
  rw [← exp_add, ← exp_add, exp_le_one_iff]
  have : -1 / slack P = -100 * Thermal.horizon P :=
    (div_eq_iff z.ne').mpr (by linarith [s.horizon_mul])
  linarith [s.horizon]

lemma absorb {b : ℝ} (hb : 0 ≤ b) :
    exp (b/2 + P/2) + 1 + 1 ≤ exp (b/2 + P) := by
  rw [show b/2 + P = (b/2 + P/2) + P/2 by ring, exp_add (b/2 + P/2)]
  have : 3 ≤ exp (P/2) := le_trans (by linarith [s.largeR]) (add_one_le_exp _)
  have : 1 ≤ exp (b/2 + P/2) := one_le_exp (by positivity)
  nlinarith

end Chime.Size
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
