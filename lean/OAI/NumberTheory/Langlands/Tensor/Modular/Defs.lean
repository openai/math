module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Dyadic costs in number fields -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {K : Type} [Field K]

/-- Finite cost: dyadic with bounded denominator (negative
costs impose divisibility). -/
def Denom (x : K) (d : ℝ) : Prop := IsIntegral ℤ ((2 : K) ^ ⌊d⌋ * x)

/-- Infinite cost. -/
def Arch (x : K) (d : ℝ) : Prop := ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ) ^ d

/-- Simultaneous cost (in both senses at once; bound on bits). -/
structure Bits (x : K) (d : ℝ) : Prop where
  denom : Denom x d
  arch : Arch x d

/-- Error through -d bits: sum of finite-small and infinite-small. -/
def Error (x : K) (d : ℝ) : Prop :=
  ∃ y, Denom y d ∧ Arch (x - y) d

end OAI.NumberTheory.Langlands.Tensor.Modular
