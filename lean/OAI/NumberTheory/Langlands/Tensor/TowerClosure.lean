module

public import OAI.NumberTheory.Langlands.Tensor.TowerAPI
import OAI.NumberTheory.Langlands.Tensor.TowerProof
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem towerAPI : TowerAPI :=
  @proveTowerAPI placementAPI

end OAI.NumberTheory.Langlands.Tensor
