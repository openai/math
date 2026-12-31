module

public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
import OAI.NumberTheory.Langlands.Tensor.Curvature.Price
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.Closure
import OAI.NumberTheory.Langlands.Bose.ParallelogramClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem curvatureAPI : CurvatureAPI :=
  @Curvature.curvatureProof extensionAPI placementAPI gapBlowupAPI Bose.parallelogram

end OAI.NumberTheory.Langlands.Tensor
