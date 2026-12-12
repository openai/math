module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-! # All peak periods are curve periods -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential
open Drive

def PeakPeriods : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ι : Type) [DecidableEq ι] [Fintype ι]
    (P : Peak K ι) (W : Vertex K ι), P.IsLetter W → ∀ i j, W.P i j ∈ Curves.periodField

end OAI.NumberTheory.Transcendence.Exponential
