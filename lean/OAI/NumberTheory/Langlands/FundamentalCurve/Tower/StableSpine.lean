module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Closed.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI

/-!
Stable spaces closing at the geometric spine.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Level Forms
open scoped Forms.Closed

variable {B : Base} [B.Valid] [B.R.NeutralTensor] [Points B.k]
  [Points.HeightAPI B.k] [Points.AccessAPI B.k]

attribute [local instance]
  HaveLevelScores.proved running_proved

public theorem Level.stable_spine {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CoreScores] : L.Stable := by
  infer_instance

public theorem coherentSt_spine (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    T.CoherentSt := by
  infer_instance

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
