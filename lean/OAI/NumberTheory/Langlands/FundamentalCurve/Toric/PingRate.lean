module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Decode
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Ping rate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Real
variable {m : ℕ} (h : (2:ℝ)^2048 ≤ m)
include h

lemma pingRate_pos : 0 < pingRate m := by
  growth unfold [pingRate] [h]

lemma pingRate_le : pingRate m ≤ 1 / m := by
  rw [pingRate, Real.log_pow]
  have hm : 0 < (m:ℝ) := by growth [h]
  apply one_div_le_one_div_of_le hm
  have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (show (0:ℝ) < 2 by norm_num)) hm.le
  linear_combination 100*this + 49*hm.le

lemma pingRate_one : pingRate m ≤ 1 := by
  growth [h,pingRate_le h]

lemma pingRate_full : pingRate m * Real.log (2^m) = 1/100 := by
  have : 0 < Real.log (2^m) := by growth [h]
  unfold pingRate
  field_simp

lemma pingRate_twin : volumeRate (pingRate m) (Twin m) = 2/100 := by
  rw [volumeRate,Twin,Nat.card_prod,Nat.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),mul_add,pingRate_full h]
  norm_num


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
