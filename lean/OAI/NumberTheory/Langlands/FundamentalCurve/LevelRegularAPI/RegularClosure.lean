module

public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.FundamentalCurve.RegularProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem LevelRegularAPI.proved : LevelRegularAPI := by
  exact @levelRegular_of_action SingleLevelActionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
