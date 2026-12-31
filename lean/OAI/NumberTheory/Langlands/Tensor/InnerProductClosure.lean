module

public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
import OAI.NumberTheory.Langlands.Tensor.InnerProduct
import OAI.NumberTheory.Langlands.Tensor.Minimax
import OAI.NumberTheory.Langlands.Tensor.TowerClosure
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem innerProductAdelic (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Adelic X .all ∅ := by
  exact @innerProductAdelic_of_basic towerAPI singleWitnessAPI euclideanBasic X _ _

end OAI.NumberTheory.Langlands.Tensor
