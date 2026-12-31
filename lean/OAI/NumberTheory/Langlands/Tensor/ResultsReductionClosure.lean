module

public import OAI.NumberTheory.Langlands.Tensor.Reduction
import OAI.NumberTheory.Langlands.Tensor.Closure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem euclideanReduction : EuclideanReduction := by
  exact @EuclideanReduction.from_api placementAPI reductionAPI widthAPI

end OAI.NumberTheory.Langlands.Tensor
