module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightClosureTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosurePositive

/-! Closure: the two presentations of Lie-level height agree
and hence the positive outlook obtains at all levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED

variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
  {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]

public theorem outlook_spine (L : T.Level) : L.Outlook := by
  apply L.outlook_proved T.heightSetup_proved
  intro q
  exact ((Valid.level q).motionSpectrum true).height.ge

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
