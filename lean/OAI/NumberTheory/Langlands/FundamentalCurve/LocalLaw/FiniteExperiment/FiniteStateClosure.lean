module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteExperiment
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Anchor
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Symmetry
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusion
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AtlasPhase
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Splitting
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteState

/-!
# U6: finite state model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw


theorem FiniteExperiment.finite_state
    {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] [AtPrime D]
    (E : FiniteExperiment D) : FiniteState E.toExperiments :=
  E.finite_state_of fusionTheorem.fusionResult
    (coordinates_of splittingResult rotating_atlas_result action_result)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
