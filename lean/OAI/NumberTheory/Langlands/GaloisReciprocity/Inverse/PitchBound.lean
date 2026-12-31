module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Pitch arithmetic bounds

Control of denominators and archimedean size for the recurrence
matrices and contractions at powers of good primes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

variable {E : Type*} [Field E]

/-- Bound at a prime, with specified denominator exponent and log-house
budget (in units of (log p)^1.01). -/
structure PitchSize (p : Nat.Primes) (d h : ℕ) (x : E) : Prop where
  integral : IsIntegral ℤ ((p.val : E) ^ d * x)
  bound : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ Real.exp (h * Real.log p.val ^ (1.01 : ℝ))

/-- Pitch bound with constant `A` at displacement `k`. -/
abbrev PitchBound (A : ℕ) (p : Nat.Primes) (k : ℤ) (x : E) : Prop :=
  PitchSize p (A * (-k).toNat) (A * (k.natAbs + 1)) x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
