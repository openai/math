module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

public theorem heightSetup_proved
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.HeightSetup := by
  let := TowerCompletionAPI.proved
  let := LevelCoverAPI.proved
  let := BaseFormCompleteAPI.proved
  exact T.heightSetup

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
