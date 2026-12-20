module

public import OAI.NumberTheory.RankCircuits.Cash.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Real

public section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

@[cash_rule rhs]
theorem realSqrt (x : ℝ) :
    0 ≤ √x ∧
    x ≤ √x^2 ∧
    (x < 0 ∨ √x^2 = x) ∧
    (√x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < √x) :=
  ⟨Real.sqrt_nonneg _,
   by rw [Real.sq_sqrt']; exact le_max_left _ _,
   (lt_or_ge x 0).imp_right Real.sq_sqrt,
   (le_or_gt x 0).imp_left Real.sqrt_eq_zero_of_nonpos,
   (le_or_gt x 0).imp_right Real.sqrt_pos.mpr⟩

@[cash_rule lhs]
theorem realFloor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

@[cash_rule rhs]
theorem realCeil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

-- Natural floor and ceiling via rewriting toNat.
@[cash_rule]
theorem realNFloor (x : ℝ) :
    (⌊x⌋₊ : ℝ) = ⌊x⌋.toNat := rfl

@[cash_rule]
theorem realNCeil (x : ℝ) :
    (⌈x⌉₊ : ℝ) = ⌈x⌉.toNat := rfl

@[cash_rule]
theorem realNorm (x : ℝ) : ‖x‖ = |x| := rfl

@[cash_rule]
theorem realDist (x y : ℝ) : dist x y = |x-y| := rfl
