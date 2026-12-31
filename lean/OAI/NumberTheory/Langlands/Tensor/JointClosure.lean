module

public import OAI.NumberTheory.Langlands.Tensor.Joint.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Joint.ResultsProof
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem oneSampleAtEachPrime : Joint.Target := by
  exact @Joint.of_euclidean widthAPI euclideanAdelic

end OAI.NumberTheory.Langlands.Tensor
