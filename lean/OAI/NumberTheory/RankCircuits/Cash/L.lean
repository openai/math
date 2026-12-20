module

public import OAI.NumberTheory.RankCircuits.Cash.L.Front
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Rules

instance realLaw : Law ℝ where
  log := Real.log
  zero := Real.log_zero
  one := Real.log_one
  neg := Real.log_neg_eq_log
  strict _ _ := Real.log_lt_log
  prod _ _ := Real.log_mul
  tangent _ := Real.log_lt_sub_one_of_pos
  two := ⟨by cash [Real.log_two_gt_d9], by cash [Real.log_two_lt_d9]⟩

@[lcash_rule] theorem exp (x : ℝ) :
    0 < Real.exp x ∧ Real.log (Real.exp x) = x :=
  ⟨Real.exp_pos _, Real.log_exp _⟩

@[lcash_rule lhs] theorem logb (x y : ℝ) :
    Real.logb x y = Real.log y / Real.log x := rfl

@[lcash_rule lhs] theorem inv (x : ℝ) :
    (x⁻¹ = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ x⁻¹ ≠ 0) ∧ Real.log x⁻¹ = -Real.log x :=
  ⟨(eq_or_ne x 0).imp_left inv_eq_zero.mpr,
    (eq_or_ne x 0).imp_right inv_ne_zero, Real.log_inv x⟩

@[lcash_rule lhs] theorem abs (x : ℝ) :
    (|x| = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ 0 < |x|) ∧ Real.log |x| = Real.log x :=
  ⟨(eq_or_ne x 0).imp_left abs_eq_zero.mpr, (eq_or_ne x 0).imp_right abs_pos.mpr, Real.log_abs x⟩

@[lcash_rule] theorem sqrt (x : ℝ) :
    √x = √x ∧ (Real.log √x = Real.log x / 2 ∨ x < 0) :=
  ⟨rfl, (le_or_gt 0 x).imp_left Real.log_sqrt⟩

@[lcash_rule lhs] theorem rpow (x y : ℝ) :
    (x ^ y = 1 ∨ y ≠ 0) ∧
    (x ^ y = 0 ∨ x ≠ 0 ∨ y = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ y) ∧
    (x ≤ 0 ∨ 0 < x ^ y) ∧
    (x < 0 ∨ Real.log (x ^ y) = y * Real.log x) := by
  refine ⟨(eq_or_ne y 0).imp_left ?_, ?_,
    (lt_or_ge x 0).imp_right (fun h => Real.rpow_nonneg h y),
    (le_or_gt x 0).imp_right (fun h => Real.rpow_pos_of_pos h y),
    (lt_or_ge x 0).imp_right ?_⟩
  · rintro rfl; exact Real.rpow_zero x
  · rcases eq_or_ne x 0 with rfl|h
    · rcases eq_or_ne y 0 with k|k
      · exact .inr (.inr k)
      · exact .inl (Real.zero_rpow k)
    · exact .inr (.inl h)
  · intro h
    rcases h.eq_or_lt with rfl|p
    · rcases eq_or_ne y 0 with rfl|k
      · simp
      rw [Real.zero_rpow k, Real.log_zero, mul_zero]
    · exact Real.log_rpow p y

@[lcash_rule lhs] theorem rpowTerm (x y : ℝ) : Real.rpow x y = x ^ y := rfl

@[lcash_rule lhs] theorem npow (x : ℝ) (n : ℕ) :
    (x ^ n = 1 ∨ (n : ℝ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝ) = 0) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    Real.log (x ^ n) = n * Real.log x := by
  have r := rpow x n
  rw [Real.rpow_natCast] at r
  exact ⟨r.1, r.2.1, (eq_or_ne x 0).imp_right (pow_ne_zero n), Real.log_pow x n⟩

@[lcash_rule lhs] theorem zpow (x : ℝ) (n : ℤ) :
    (x ^ n = 1 ∨ (n : ℝ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝ) = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ n) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    Real.log (x ^ n) = n * Real.log x := by
  have r := rpow x n
  rw [Real.rpow_intCast] at r
  exact ⟨r.1, r.2.1, r.2.2.1, (eq_or_ne x 0).imp_right (zpow_ne_zero n), Real.log_zpow x n⟩

@[lcash_rule lhs] theorem natGap (n : ℕ) :
    (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) :=
  (Nat.eq_zero_or_pos n).imp Nat.cast_eq_zero.mpr (fun h => by exact_mod_cast h)

@[lcash_rule lhs] theorem intGap (n : ℤ) :
    (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) ∨ (n : ℝ) ≤ -1 := by
  exact_mod_cast (show n = 0 ∨ 1 ≤ n ∨ n ≤ -1 by omega)

@[lcash_rule lhs] theorem natLogFacts {K : Type*} [NatCast K] (b x : ℕ) :
    ((Nat.log b x : ℕ) : K) = Nat.log b x ∧
    (Nat.log b x = 0 ∨ 1 < b) ∧
    (Nat.log b x = 0 ∨ 1 < x) ∧
    (b ^ Nat.log b x ≤ x ∨ x = 0) ∧
    (x < b ^ (Nat.log b x + 1) ∨ b ≤ 1) :=
  ⟨rfl, (le_or_gt b 1).imp_left (fun h => Nat.log_of_left_le_one h x),
   (le_or_gt x 1).imp_left (fun h => by rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp),
   or_iff_not_imp_right.mpr (Nat.pow_log_le_self b),
   (lt_or_ge 1 b).imp_left (fun h => Nat.lt_pow_succ_log_self h x)⟩

@[lcash_rule lhs] theorem natClogFacts {K : Type*} [NatCast K] (b x : ℕ) :
    ((Nat.clog b x : ℕ) : K) = Nat.clog b x ∧
    (Nat.clog b x = 0 ∨ 1 < b) ∧
    (x ≤ b ^ Nat.clog b x ∨ b ≤ 1) ∧
    (Nat.clog b x = 0 ∨ b ^ Nat.clog b x < x*b) := by
  refine ⟨rfl, (le_or_gt b 1).imp_left (fun h => Nat.clog_of_left_le_one h x),
    (lt_or_ge 1 b).imp_left (fun h => Nat.le_pow_clog h x), ?_⟩
  rcases le_or_gt b 1 with g|g
  · exact .inl (Nat.clog_of_left_le_one g x)
  rcases le_or_gt x 1 with h|h
  · left; rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp
  have t := Nat.pow_pred_clog_lt_self g h
  generalize Nat.clog b x = z at t ⊢
  cases z with
  | zero => exact .inl rfl
  | succ z =>
    right
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right t (by omega)

@[lcash_rule lhs] theorem natLog2 {K : Type*} [NatCast K] (x : ℕ) :
    (x.log2 : K) = Nat.log 2 x := by rw [Nat.log2_eq_log_two]
