module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.WireMatchSteps
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveMatch.proved : HaveMatch := by
  exact @haveMatch Transverse.BaseStrongAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
