module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# Shift relations

Interface connecting Frobenius recurrence to the word and moment arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Polynomial Real

structure Shift (d r : ℕ) where
  a : Fin (d + 1) → Fin r → ℤ
  p : Fin (d + 1) → ℤ
  cancel : ∀ i k, ∑ j, p j * (a j i * a j k) = 0

variable {d r : ℕ}

/-- `a` linearizes the given recurrence. -/
def Shift.Compatible (s : Shift d r) (q : ℤ[X]) : Prop :=
  ∀ j, q ∣ X ^ (j : Fin (d+1)).val - ∑ i, s.a j i • ((X : ℤ[X]) ^ (i : ℕ))

/-- Quantitative non-cancellation on moment inputs with peak at `c`. -/
def Shift.Detects (s : Shift d r) (c : Fin (d+1)) (E A D : ℝ) : Prop :=
  ∀ b : Fin (d+1) → ℝ,
    (∀ j, b j ∈ Set.Icc 0 (A * E ^ j.val)) → A⁻¹ * E ^ c.val ≤ b c →
      (∑ j, s.p j * b j) ∈ Set.Icc D⁻¹ D

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
