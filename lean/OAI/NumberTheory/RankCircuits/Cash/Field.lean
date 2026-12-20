module

public import OAI.NumberTheory.RankCircuits.Cash.Frontend
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Int.Cast.Lemmas

/-! Cash rules for ordered fields. -/
public section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

open Proof

attribute [local instance] Setup.f Setup.o
local instance h {K} [Setup K] : IsStrictOrderedRing K := Setup.h

universe u

variable {K : Type u} [Setup K]

@[cash_rule atField]
theorem div_rule (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y

@[cash_rule rhs atField]
theorem abs_rule (x : K) : 0 ≤ |x| ∧ x ≤ |x| ∧ -x ≤ |x| ∧ (|x| = x ∨ |x| = -x) :=
  ⟨abs_nonneg _, le_abs_self _, neg_le_abs _, abs_choice x⟩

@[cash_rule rhs atField]
theorem max_rule (x y : K) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice x y⟩

@[cash_rule lhs atField]
theorem min_rule (x y : K) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left _ _, min_le_right _ _, min_choice x y⟩

@[cash_rule rhs atField]
theorem inv_rule (x : K) :
    (0 ≤ x⁻¹ ∨ x < 0) ∧ (x⁻¹ ≤ 0 ∨ 0 < x) ∧
    (0 < x⁻¹ ∨ x ≤ 0) ∧ (x⁻¹ < 0 ∨ 0 ≤ x) ∧
    (x = 0 ∨ x*x⁻¹ = 1) := by
  rw [inv_nonneg, inv_nonpos, inv_pos, inv_neg'']
  refine ⟨le_or_gt _ _, le_or_gt _ _, lt_or_ge _ _, lt_or_ge _ _, ?_⟩
  exact or_iff_not_imp_left.mpr fun hx => mul_inv_cancel₀ hx

@[cash_rule atField]
theorem zpowOfNat (x : K) (n : Nat) :
    x ^ (OfNat.ofNat n : ℤ) = x ^ n :=
  zpow_natCast _ _

@[cash_rule atField] theorem zpowCast (x : K) (n : Nat) :
    x ^ (n : ℤ) = x ^ n := zpow_natCast _ _

@[cash_rule atField] theorem zpowNeg (x : K) (n : ℤ) :
    x ^ (-n) = (x ^ n)⁻¹ := zpow_neg _ _

@[cash_rule atField] theorem smulN (n : Nat) (x : K) :
    n • x = n*x := nsmul_eq_mul _ _

@[cash_rule atField] theorem castNatAdd (x y : Nat) :
    (↑(x+y) : K) = (x : K) + y := Nat.cast_add _ _

@[cash_rule atField] theorem castNatMul (x y : Nat) :
    (↑(x*y) : K) = (x : K) * y := Nat.cast_mul _ _

@[cash_rule atField] theorem castNatPow (x : Nat) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Nat.cast_pow _ _

@[cash_rule atField] theorem castNatMax (x y : Nat) :
    (↑(max x y) : K) = max (x : K) y := Nat.cast_max _ _

@[cash_rule atField] theorem castNatMin (x y : Nat) :
    (↑(min x y) : K) = min (x : K) y := Nat.cast_min _ _

@[cash_rule atField] theorem castNatSucc (x : Nat) :
    (↑(x.succ) : K) = (x : K) + 1 := Nat.cast_succ _

@[cash_rule atField] theorem castNatSub (x y : Nat) :
    (↑(x-y) : K) = max ((x : K) - y) 0 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

@[cash_rule atField] theorem castIntAdd (x y : Int) :
    (↑(x+y) : K) = (x : K) + y := Int.cast_add _ _

@[cash_rule atField] theorem castIntMul (x y : Int) :
    (↑(x*y) : K) = (x : K) * y := Int.cast_mul _ _

@[cash_rule atField] theorem castIntPow (x : Int) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Int.cast_pow _ _

@[cash_rule atField] theorem castIntMax (x y : Int) :
    (↑(max x y) : K) = max (x : K) y := Int.cast_max

@[cash_rule atField] theorem castIntMin (x y : Int) :
    (↑(min x y) : K) = min (x : K) y := Int.cast_min

@[cash_rule atField] theorem castIntNeg (x : Int) :
    (↑(-x) : K) = -(x : K) := Int.cast_neg _

@[cash_rule atField] theorem castIntSub (x y : Int) :
    (↑(x-y) : K) = (x : K) - y := Int.cast_sub _ _

@[cash_rule atField] theorem castIntAbs (x : Int) :
    (↑(|x|) : K) = |(x : K)| := Int.cast_abs

@[cash_rule atField] theorem castIntNum (n : Nat) :
    ((OfNat.ofNat n : Int) : K) = n := Int.cast_natCast n

@[cash_rule atField] theorem castIntOfNat (n : Nat) :
    ((Int.ofNat n : Int) : K) = n := Int.cast_natCast n

@[cash_rule atField] theorem castIntNat (n : Nat) :
    ((n : Int) : K) = n := Int.cast_natCast n

@[cash_rule atField] theorem castIntToNat (x : Int) :
    (x.toNat : K) = max (x : K) 0 := by
  rw [← castIntNat, Int.toNat_eq_max, castIntMax, Int.cast_zero]

@[cash_rule rhs atField]
theorem natNonneg (x : Nat) : 0 ≤ (x : K) := Nat.cast_nonneg _

@[cash_rule atField]
theorem natCastAlt (x : Nat) : NatCast.natCast x = (x : K) := rfl

@[cash_rule atField]
theorem intCastAlt (x : Int) : IntCast.intCast x = (x : K) := rfl

@[cash_rule atField] theorem castIntNatAbs (x : Int) :
    (x.natAbs : K) = |(x : K)| := by
  rw [← castIntNat, Int.natCast_natAbs, castIntAbs]

@[cash_rule atField] theorem castNatPred (x : Nat) :
    (x.pred : K) = ↑(x - 1) := rfl

@[cash_rule atField] theorem castNatMod (x y : Nat) :
    (↑(x % y) : K) = x - y*↑(x / y) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

@[cash_rule lhs atField] theorem castNatDiv (x y : Nat) :
    (↑(x / y) : K) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  refine ⟨Nat.cast_le.mpr (Nat.div_le_self x y), Nat.div_mul_le_self x y, ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ⟨.inl rfl, .inl (Nat.div_zero _)⟩
  · exact ⟨.inr ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)), .inr hy⟩

@[cash_rule atField] theorem powAdd (x : K) (m n : Nat) :
    x ^ (m+n) = x^m * x^n := pow_add _ _ _

@[cash_rule atField] theorem powSucc (x : K) (n : Nat) :
    x ^ n.succ = x^n * x := pow_succ _ _

@[cash_rule rhs atField] theorem powFacts (x : K) (n : Nat) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) :=
  ⟨(le_or_gt 0 x).imp_left fun h => pow_nonneg h _,
   (lt_or_ge 0 x).imp_left fun h => pow_pos h _,
   (le_or_gt 1 x).imp_left fun h => one_le_pow₀ h⟩

@[cash_rule atField] theorem smulK (x y : K) :
    x • y = x * y := rfl

@[cash_rule atField] theorem smulZ (n : Int) (x : K) :
    n • x = n*x := by simp

-- Fin expressions; just treating the value and adding the upper bound.
--
-- Here the trigger is a Fin.val under the cast; we don't rewrite arithmetic on Fin.
@[cash_rule rhs atField] theorem fin_bound {n : Nat} (x : Fin n) :
    0 ≤ (x.val : K) ∧ x.val < n := ⟨Nat.cast_nonneg _, x.isLt⟩

instance {n : Nat} (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding (Fin n) K where
  order := inferInstance
  send x := x.val
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt (show x.val < y.val from h)

@[cash_rule atField] theorem decimalNeg (m d : Nat) :
    (OfScientific.ofScientific m true d : K) = m / 10^d :=
  Lean.Grind.LawfulOfScientific.ofScientific_def

@[cash_rule atField] theorem decimalPos (m d : Nat) :
    (OfScientific.ofScientific m false d : K) = m * 10^d :=
  Lean.Grind.LawfulOfScientific.ofScientific_def
