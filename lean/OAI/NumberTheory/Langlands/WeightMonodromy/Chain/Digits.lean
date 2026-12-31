module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
public import OAI.NumberTheory.Langlands.Cp.SenBasic
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Tariff loss over Cp

A potential proportional to digit sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open Tensor

variable (p : ℕ) [hp : Fact p.Prime]

private lemma p1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private lemma digits (n : ℕ) :
    ((p.digits n).sum : ℝ) ≤ 4 * p * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    have h : 2*(n/p) ≤ n := (Nat.mul_le_mul_right _ hp.out.two_le).trans (Nat.mul_div_le _ _)
    have h' : 2*(↑(n/p) : ℝ) ≤ n := by exact_mod_cast h
    have s : Real.sqrt ↑(n/p) ≤ 3/4 * Real.sqrt n := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
      exact ⟨by positivity, by linarith⟩
    rw [Nat.digits_def' hp.out.one_lt hn,List.sum_cons,Nat.cast_add]
    have m : (↑(n%p) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n hp.out.pos).le
    have x : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt hn)
    linarith only [ih (n/p) (Nat.div_lt_self hn hp.out.one_lt), m,
      mul_le_mul_of_nonneg_left s (Nat.cast_nonneg' p),
      mul_le_mul_of_nonneg_left x (Nat.cast_nonneg' p)]


def digitRate := Real.log p / (p-1 : ℝ)

private lemma legendre (n : ℕ) :
    Real.log ‖(n.factorial : Cp p)‖ =
      digitRate p * ((p.digits n).sum - n : ℝ) := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Padic.valuation_natCast,
    Real.log_zpow, Int.cast_neg, Int.cast_natCast]
  have e := congrArg (Nat.cast (R := ℝ)) (sub_one_mul_padicValNat_factorial (p := p) n)
  rw [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le _ _)] at e
  rw [← neg_sub _ ((p.digits n).sum : ℝ), ← e, digitRate]
  have := sub_pos.mpr (p1 p)
  field_simp

def digitCost := digitRate p * (4 * p)

lemma digitRate_pos : 0 < digitRate p :=
  div_pos (Real.log_pos (p1 p)) (sub_pos.mpr (p1 p))

lemma digitCost_nonneg : 0 ≤ digitCost p :=
  mul_nonneg (digitRate_pos p).le (by positivity)


lemma digitLoss {τ : Tariff (Cp p)} (hs : τ.side = 0) (ha : ∀ x, τ.abs x = ‖x‖) :
    Penalty.Loss τ (τ.scale * digitCost p) := by
  have d := mul_nonneg τ.scale_pos.le (digitRate_pos p).le
  refine ⟨hs, mul_nonneg τ.scale_pos.le (digitCost_nonneg p),
    fun n => τ.scale * digitRate p * (p.digits n).sum, fun _ => mul_nonneg d (by positivity),
    fun n => (mul_le_mul_of_nonneg_left (digits p n) d).trans_eq (by rw [digitCost]; ring),
    fun n k h => ?_⟩
  have c : 0 < ‖(n.choose k : Cp p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
  have f (k : ℕ) : ‖(k.factorial : Cp p)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have e := legendre p n
  rw [← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul,Nat.cast_mul,norm_mul,norm_mul,
    Real.log_mul (mul_ne_zero c.ne' (f _)) (f _), Real.log_mul c.ne' (f _),
    legendre, legendre, Nat.cast_sub h] at e
  rw [Tariff.charge, ha, wlog_pos_arg c, ← WithBot.coe_mul, WithBot.coe_le_coe]
  apply le_of_eq
  linear_combination -τ.scale * e

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
