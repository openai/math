module

public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
import OAI.NumberTheory.Langlands.Tensor.Modular.Powering
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem poweringAPI : PoweringAPI := by
  let := spectrumAPI
  exact Modular.powering

end OAI.NumberTheory.Langlands.Tensor
