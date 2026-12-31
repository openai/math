module

public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
import OAI.NumberTheory.Langlands.Tensor.Modular.Rules
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure

/-! # Modular comparison: proofs -/

namespace OAI.NumberTheory.Langlands.Tensor

public theorem modularAPI : ModularAPI := by
  let := spectrumAPI
  exact Modular.api

end OAI.NumberTheory.Langlands.Tensor
