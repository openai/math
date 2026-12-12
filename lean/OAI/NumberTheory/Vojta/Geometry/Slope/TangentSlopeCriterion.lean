module

public import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl

/-!
# Tangent slopes on a product-formula field

Transfer from LogJac to (co)tangent slopes via the first-integrals argument.
-/

@[expose] public section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry

/-- From LogJac transfer to the slope bound on the tangent space
(with the unit-dlog refinement at places with a counting step). -/
def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c

end OAI.NumberTheory.Vojta.Geometry
