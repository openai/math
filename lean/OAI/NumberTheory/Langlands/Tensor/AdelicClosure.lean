module

public import OAI.NumberTheory.Langlands.Tensor.ResultsAdelic
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem adelicComparison : AdelicComparison := by
  exact @EuclideanAdelic.comparison widthAPI euclideanAdelic

end OAI.NumberTheory.Langlands.Tensor
