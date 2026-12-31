module

public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel

/-! Closure of height embedding given stability. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms

variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
  {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
  [Framed.FlatProductLaw]
  [Algebra K0 B.k] [B.ScalarCompat] [Points B.k]
  [Points.HeightAPI B.k] [Points.FramesAPI B.k]

public theorem hasToSt_spine (L : T.Level) [L.CoreScores] [L.Stable] : L.HasToSt := by
  let := L.outlook_spine
  exact L.hasToSt_proved Base.ScalarCompat.compat

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
