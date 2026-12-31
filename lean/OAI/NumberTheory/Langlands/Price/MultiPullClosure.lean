module

public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
import OAI.NumberTheory.Langlands.Price.MultiPullProof
import OAI.NumberTheory.Langlands.DG.DeepClose

namespace OAI.NumberTheory.Langlands.Price

public theorem multiPullAPI_closed : MultiPullAPI := by
  exact @proveMultiPullAPI DG.strictifyLaw

end OAI.NumberTheory.Langlands.Price
