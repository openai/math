module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard

/-! Closure: Weil map. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem haveWeilMap : HaveWeilMap := by
  exact Picard.proved.2.2

end OAI.NumberTheory.Langlands.FundamentalCurve
