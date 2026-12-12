module

public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Jacobian control on GloballyValuedFields

The arithmetic ultralimit will satisfy `GloballyValuedField.LogJac`. Roughly this says that
on finite-type purely transcendental subfields, the determinant heights of tuples of
differentials dlog y (with an independent chart at each place)
are bounded above by the corresponding reduced boundary counts.
In this GloballyValuedField normalization these counts are integrals of a step weight τ,
zero e.g. in the Archimedean region in the intended application.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

/-- Primitive step data for counting costs. τ = 0 also signals no charge. -/
structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

/-- Archimedean-free GloballyValuedField Jacobian inequality after dividing by a scale. -/
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
