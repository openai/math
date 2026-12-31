module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Phase measure in a cut stability

Definition only; existence and properties in `Regular.Phase`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open MeasureTheory Filter Topology

variable {C : TriCat} (P : Price C)

/-- Finite measure whose CDF is the right limit of the mass function
of lower parts. In a regular price this limit agrees with the function. -/
def phase (X : C) : FiniteMeasure ℝ :=
  Classical.epsilon fun μ =>
    ∀ t : ℝ, Tendsto (fun u => P.mass (P.lower u X)) (𝓝[>] t)
      (𝓝 (μ.toMeasure.real (Set.Iic t)))

/-- Unbundled phase measure. -/
abbrev τ (X : C) : Measure ℝ := (P.phase X).toMeasure

end OAI.NumberTheory.Langlands.Price
