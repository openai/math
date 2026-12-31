module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Prime signal and uniform errors

Shared interface for thm:D via a smoothed Z:dyadic.

Primes indexed by `FinPlace ℚ` (all rational primes, norm equal to the prime).
Allow omissions by setting coefficients to zero there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Analysis.Langlands

open Filter
open scoped ContDiff

/-- Smooth compactly supported tests with uniform support and first-order derivative bounds.
Need not be Gevrey. -/
structure Family (Φ : Set (ℝ → ℂ)) : Prop where
  support : ∃ R : ℝ, 0 ≤ R ∧ ∀ φ ∈ Φ, Function.support φ ⊆ Set.Icc (-R) R
  smooth : ∀ φ ∈ Φ, ContDiff ℝ ∞ φ
  bound (n : ℕ) (_ : n ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ ∈ Φ, ∀ x : ℝ, ‖iteratedDeriv n φ x‖ ≤ K

/-- Prime signal rotated by `exp(-itx)`. Same absolute value. -/
def signal (a : FinPlace ℚ → ℂ) (φ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' v : FinPlace ℚ,
    ((Real.log v.q / v.q : ℝ) : ℂ) *
      Complex.exp ((Complex.I * t) * ((Real.log v.q - x : ℝ) : ℂ)) *
      φ (Real.log v.q - x) * a v

/-- Uniform error at exponent `r`, with one log of the frequency and powers
of log of prime scale. Constants can depend on all data other than φ,t,x. -/
def Error (Φ : Set (ℝ → ℂ)) (r : ℝ) (Y : (ℝ → ℂ) → ℝ → ℝ → ℂ) : Prop :=
  ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧ ∀ φ ∈ Φ, ∀ (t x : ℝ), 0 ≤ x →
    ‖Y φ t x‖ ≤ C * (1 + Real.log (2 + |t|)) * (1 + x) ^ P * Real.exp (r * x)

/-- Smoothed (unnormalized) analogue of Z:dyadic. -/
def MainLaw (Φ : Set (ℝ → ℂ)) (a : FinPlace ℚ → ℂ) (β : ℝ) (m : ℂ) : Prop :=
  Error Φ (β - 1 / 2) fun φ t x =>
    signal a φ t x - (m * laplace φ ((β : ℂ) + Complex.I * t)) * Real.exp (β * x)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
