module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds

/-!
# Longer version of the quick disk estimate

To read with `CuspComparison.EntropyReadingBounds`. Keeps the “any disk realization”
and uniform large-truncation quantifiers, thus also useful with
more specific disk selections (e.g. one common outer parallelogram).
-/

@[expose] public section

noncomputable section
open Filter Real
open scoped UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open CuspComparison

def DiskCostEstimate : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (k : ℝ), 1 ≤ k →
    ∀ {X : Type} [Fintype X] {ε : ℝ}, 0 < ε →
    ∀ᶠ R in atTop, ∀ (x : X → ℂ), (∀ i, ‖x i‖ ≤ B * √k) →
      ∀ v : RoundTrip k R x, Quick v C ε

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
