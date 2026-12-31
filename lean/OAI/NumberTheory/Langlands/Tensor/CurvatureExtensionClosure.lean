module

public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
import OAI.NumberTheory.Langlands.Tensor.Extension.Complete
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem extensionAPI : ExtensionAPI :=
  @Extension.extensionProof gaugeAPI upgradeAPI

end OAI.NumberTheory.Langlands.Tensor
