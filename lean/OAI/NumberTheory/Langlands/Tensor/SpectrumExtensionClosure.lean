module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionAPI
import OAI.NumberTheory.Langlands.Tensor.Extension.Complete
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem modularExtensionAPI : ModularExtensionAPI :=
  @Extension.modularExtensionProof gaugeAPI upgradeAPI

end OAI.NumberTheory.Langlands.Tensor
