module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Quasipolynomial bounds for L-values
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def IntegerBound (z : ℂ) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧ ∀ f : Polynomial ℤ, f ≠ 0 →
    Polynomial.aeval z f ≠ 0 ∧
      -Real.logb 2 ‖Polynomial.aeval z f‖ ≤
        (2 : ℝ) ^ (C * Real.logb 2
          (3 + (f.natDegree : ℝ) + Real.logb 2 (⨆ i, ‖f.coeff i‖)) ^ C)

/-- Example after cor:algebraic. -/
structure DirichletBounds : Prop where
  all (i : DLIndex) : IntegerBound i.val
  zeta : IntegerBound (riemannZeta 3)
  catalan : IntegerBound (∑' m : ℕ, (-1 : ℂ)^m / (2*m+1)^2)

end OAI.NumberTheory.Transcendence.MixedTate
