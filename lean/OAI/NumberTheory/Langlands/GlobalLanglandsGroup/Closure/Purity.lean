module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuClosure

/-! Through-rank comparison. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions

attribute [local instance] _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam

/-- P6 pu:main, any coefficient assignment, using only the forward hypotheses
`WeakCorrTo`, `TwistTo` for the given field and range of ranks. -/
theorem puRank {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] [HasCoeff T.K] :
    PuResult T.K := by
  have := EnoughSpectra.proved
  intro F _ _ ι
  exact puResult T.K ι

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
