module

public import OAI.NumberTheory.Langlands.Tensor.MinimalAPI
import OAI.NumberTheory.Langlands.Tensor.Minimal
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem modularMinimalAPI : ModularMinimalAPI :=
  @minimalProof placementAPI

end OAI.NumberTheory.Langlands.Tensor
