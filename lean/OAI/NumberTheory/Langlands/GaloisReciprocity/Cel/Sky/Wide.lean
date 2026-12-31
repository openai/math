module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Fare

/-! Finite per-place tests. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {D : Ports C}
  {E : (TimeGroup K → ℝ) → ℝ≥0∞}

/-- Stationary certificate. -/
structure Wide (l : Label K C) (D : Ports C) (E : (TimeGroup K → ℝ) → ℝ≥0∞)
    (m : D.Place → ProbabilityMeasure (ℤ → K)) : Prop where
  plays (v) : Plays l (D.links v) (m v)
  allows (F G : Profile K) : Reads l.mark F → Reads l.mark G →
    ∀ (S : Finset D.Place) (J : Finset ℕ+),
      Allow E F.profile G.profile
        (∑ v ∈ S, D.wt v * fare (D.e v) J (m v) (F-G) (G-F))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
