module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Topology.Order.WithTop

/-! # Logarithmic prices and soft maxima -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Exponential of a log price (`exp (-∞) = 0`). -/
def wexp : WithBot ℝ → ℝ
  | ⊥ => 0
  | (x : ℝ) => Real.exp x

/-- Logarithm (`log 0 = -∞`; defined as `-∞` also on negatives). -/
def wlog (x : ℝ) : WithBot ℝ := if 0 < x then Real.log x else (⊥ : WithBot ℝ)

/-- Soft maximum for finitely many log prices. -/
def soft {ι : Type*} (w : ℝ) (f : ι → WithBot ℝ) : WithBot ℝ :=
  if 0 < w then
    (↑w : WithBot ℝ) * wlog (∑ᶠ i, wexp ((↑(w⁻¹) : WithBot ℝ) * f i))
  else
    ⨆ i, f i

end OAI.NumberTheory.Langlands.Tensor
