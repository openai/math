module

public import OAI.NumberTheory.Langlands.Tensor.CanopyBasic
public import OAI.NumberTheory.Langlands.Tensor.CanopyAdelic
import OAI.NumberTheory.Langlands.Tensor.CanopyFromEuclidean
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure

/-!
# P1 comparison on products of tripods
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

theorem canopyBasic : CanopyBasic := by
  exact canopyFromEuclidean euclideanBasic

theorem canopyAdelic : CanopyAdelic := by
  exact canopyAdelic_of_basic canopyBasic

end OAI.NumberTheory.Langlands.Tensor
