module

public import OAI.NumberTheory.Langlands.MerBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Functions of order ≤ 1
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MerUnits

/-- Entire function of order at most one. -/
structure EntireOrderOne (f : MerUnits) : Prop where
  ord_nonneg (z : ℂ) : 0 ≤ f.ord z
  growth : ∀ a : ℝ, 1 < a → ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ a)

/-- Quotient of two entire functions of order at most one. -/
def QuotOrderOne (f : MerUnits) : Prop :=
  ∃ g h : MerUnits, g.EntireOrderOne ∧ h.EntireOrderOne ∧ f = g / h

/-- Divisor has exponent of convergence ≤ 1. -/
def GoodCount (m : ℂ → ℤ) : Prop :=
  ∀ a : ℝ, 1 < a → Summable (fun z ↦ |(m z : ℝ)| * (1 + ‖z‖) ^ (-a))

end OAI.NumberTheory.Langlands.MerUnits
