module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic tails off shrinking neighborhoods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Neighborhood in the time group of a Lie group. -/
def expBox (r : ℝ) : Set (TimeGroup G) :=
  {z | |z.1.toAdd| ≤ r ∧ ∃ X : LieAlg G, ‖X‖ ≤ r ∧ LieAlg.exp X = z.2}

/-- On bounded time windows, the mass outside balls about 1 grows at most
logarithmically with the reciprocal radius. -/
def LogTail [MeasurableSpace G] (μ : Measure (TimeGroup G)) : Prop :=
  ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    μ ({z | |z.1.toAdd| ≤ T} \ expBox r) ≤ ENNReal.ofReal (C * Real.log (2 / r))

end OAI.NumberTheory.Langlands.TimeGroup
