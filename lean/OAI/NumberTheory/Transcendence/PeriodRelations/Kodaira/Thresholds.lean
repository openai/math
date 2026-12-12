module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Generation

/-! Existence of generation thresholds (companion to Spec). -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler TopologicalSpace

def Existence : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
    [CompactSpace X] (ω : KForm X), ∃ C, GenerationBound ω C

end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
