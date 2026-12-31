module

public import OAI.NumberTheory.Langlands.Tensor.Tripods.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Tripods.ResultsProof
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.Closure
import OAI.NumberTheory.Langlands.Tensor.CanopyClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem tripodComparison : Tripods.Target := by
  exact @Tripods.of_canopy placementAPI widthAPI reductionAPI canopyAdelic

end OAI.NumberTheory.Langlands.Tensor
