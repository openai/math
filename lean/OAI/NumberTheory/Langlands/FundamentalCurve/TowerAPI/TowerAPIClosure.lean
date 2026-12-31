module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem TowerAPI.proved : TowerAPI := by
  exact @TowerAPI.mk LevelAPI.proved TowerCompletionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
