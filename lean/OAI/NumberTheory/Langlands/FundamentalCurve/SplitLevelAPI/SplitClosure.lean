module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverRealizationAPI.RealizeClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem SplitLevelAPI.proved : SplitLevelAPI := by
  exact @proveSplitLevelAPI ContinuationCoverAPI.proved CoverRealizationAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
