module

public import OAI.NumberTheory.RankCircuits.Cash.L
public import OAI.NumberTheory.RankCircuits.Cash.NSA
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-! Hyperreal extension for lcash. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.L.HRules

open OAI.NumberTheory.RankCircuits.NSA

instance hyperLaw : Law ℝˢ where
  log := hlog
  zero := by standardize; exact Real.log_zero
  one := by standardize; exact Real.log_one
  neg := by standardize; exact Real.log_neg_eq_log
  strict := by standardize; exact Law.strict (K := ℝ)
  prod := by standardize; exact Law.prod (K := ℝ)
  tangent := by standardize; exact Law.tangent (K := ℝ)
  two := by standardize; exact Law.two (K := ℝ)

@[lcash_rule lhs] theorem stdLog (x : ℝ) : std (Real.log x) = hlog (std x) :=
  by standardize; rfl

@[lcash_rule lhs] theorem stdExp (x : ℝ) : std (Real.exp x) = hexp (std x) :=
  by standardize; rfl

@[lcash_rule lhs] theorem stdLogb (x y : ℝ) :
    std (Real.logb x y) = hlog (std y) / hlog (std x) :=
  by standardize; rfl

@[lcash_rule lhs] theorem stdRpow (x y : ℝ) :
    std (x ^ y) = std x ^ std y :=
  by standardize; rfl

@[lcash_rule lhs] theorem stdRpowFn (x y : ℝ) :
    std (Real.rpow x y) = std x ^ std y :=
  stdRpow x y

@[lcash_rule] theorem exp (x : ℝˢ) :
    0 < hexp x ∧ hlog (hexp x) = x :=
  by standardize; exact Rules.exp x

@[lcash_rule lhs] theorem inv (x : ℝˢ) :
    (x⁻¹ = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ x⁻¹ ≠ 0) ∧ hlog x⁻¹ = -hlog x :=
  by standardize; exact Rules.inv x

@[lcash_rule lhs] theorem abs (x : ℝˢ) :
    (|x| = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ 0 < |x|) ∧ hlog |x| = hlog x :=
  by standardize; exact Rules.abs x

@[lcash_rule] theorem sqrt (x : ℝˢ) :
    (hsqrt x) = (hsqrt x) ∧ (hlog (hsqrt x) = hlog x / 2 ∨ x < 0) :=
  by standardize; exact Rules.sqrt x

@[lcash_rule lhs] theorem rpow (x y : ℝˢ) :
    (x ^ y = 1 ∨ y ≠ 0) ∧
    (x ^ y = 0 ∨ x ≠ 0 ∨ y = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ y) ∧
    (x ≤ 0 ∨ 0 < x ^ y) ∧
    (x < 0 ∨ hlog (x ^ y) = y * hlog x) :=
  by standardize; exact Rules.rpow x y

@[lcash_rule lhs] theorem npow (x : ℝˢ) (n : ℕ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by standardize; exact Rules.npow x n

@[lcash_rule lhs] theorem hnpow (x : ℝˢ) (n : ℕˢ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by standardize; exact Rules.npow x n

@[lcash_rule lhs] theorem zpow (x : ℝˢ) (n : ℤ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ n) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by standardize; exact Rules.zpow x n

@[lcash_rule lhs] theorem hzpow (x : ℝˢ) (n : ℤˢ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ n) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by standardize; exact Rules.zpow x n

@[lcash_rule lhs] theorem natGap (n : ℕ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) :=
  by standardize; exact Rules.natGap n

@[lcash_rule lhs] theorem hnatGap (n : ℕˢ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) :=
  by standardize; exact Rules.natGap n

@[lcash_rule lhs] theorem intGap (n : ℤ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) ∨ (n : ℝˢ) ≤ -1 :=
  by standardize; exact Rules.intGap n

@[lcash_rule lhs] theorem hintGap (n : ℤˢ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) ∨ (n : ℝˢ) ≤ -1 :=
  by standardize; exact Rules.intGap n
