module

public import OAI.NumberTheory.Langlands.MerUnits.Order
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Canonical product theorem interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MerUnits

/-- Realize an integer divisor of exponent of convergence at most one, with
logarithmic derivative from the genus-one product. -/
def CanonicalProductTheorem : Prop :=
  ∀ {m : ℂ → ℤ}, GoodCount m →
    ∃ f : MerUnits, f.QuotOrderOne ∧ f.ord = m ∧
      ∀ s t : ℂ, m s = 0 → m t = 0 →
        HasSum (fun z ↦ (m z : ℂ) * ((s-z)⁻¹ - (t-z)⁻¹)) (logDeriv f s - logDeriv f t)

end OAI.NumberTheory.Langlands.MerUnits
