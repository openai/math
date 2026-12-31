module

public import OAI.NumberTheory.Langlands.LMS.StabilizeAPI
import OAI.NumberTheory.Langlands.LMS.Deliver
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.MaxClosure
import OAI.NumberTheory.Langlands.LMS.Frame.FrameRules
import OAI.NumberTheory.Langlands.LMS.CenterClosure

/-! # Discharge HaveStabilize -/

namespace OAI.NumberTheory.Langlands.LMS

universe u v

public theorem haveStabilize : HaveStabilize.{u, v} := by
  let _ := centerAPI.{u}
  let _ := haveHeight.{u,v}
  let _ := haveMax.{u,v}
  exact Frame.deliver Frame.rules

end OAI.NumberTheory.Langlands.LMS
