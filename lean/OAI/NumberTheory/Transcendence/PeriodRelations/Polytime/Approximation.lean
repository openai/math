module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Steps
public import Mathlib.Analysis.Complex.Basic

/-! # Approximation task

Used for algorithms in the third paper of SEVEN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

/-- A pair encodes a Gaussian rational, via ordinary rational encoding. -/
def gauss (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + q.2 * Complex.I

/-- Approximate a complex number.

Given number n of desired bits of precision (unary), find a pair of rational
numbers u,v with u + iv approximating z to within absolute error 2⁻ⁿ. -/
@[pt_atom]
def ap (z : ℂ) : PTask (wₚ ⇒ₚ wₚ) :=
  INPUTP n : ℕ, FINDP q : ℚ × ℚ, ‖gauss q - z‖ ≤ ((2:ℝ)^n)⁻¹

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
