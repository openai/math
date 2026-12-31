module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard

/-! Closure: Picard trace. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem havePicardTrace : HavePicardTrace := by
  exact Picard.proved.2.1

end OAI.NumberTheory.Langlands.FundamentalCurve
