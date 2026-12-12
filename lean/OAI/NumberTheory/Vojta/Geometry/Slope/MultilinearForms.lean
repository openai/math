module

public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric

/-!
# The slope inequality applied to multilinear forms

This is the main slope/InvariantTheory statement. For a nonzero multilinear
form on a family of adelic metric spaces, the log norm integral is at
least the sum of the min slopes (formulated with integrable
majorants and lower bounds on quotient slopes).
-/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap K E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
