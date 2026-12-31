module

public import OAI.NumberTheory.Langlands.Tensor.Flats
import OAI.NumberTheory.Langlands.Tensor.Comparisons.Ascend
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem flatsAPI : FlatsAPI :=
  @Comparisons.flatsProof gaugeAPI upgradeAPI

end OAI.NumberTheory.Langlands.Tensor
