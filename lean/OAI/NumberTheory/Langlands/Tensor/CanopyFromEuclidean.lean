module

public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight
public import OAI.NumberTheory.Langlands.Tensor.CanopyBasic
public import OAI.NumberTheory.Langlands.Tensor.CanopyAdelic
import OAI.NumberTheory.Langlands.Tensor.Branching.Arithmetic
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.Minimax
import OAI.NumberTheory.Langlands.Tensor.TowerClosure

/-!
# P1 canopy comparison from Euclidean comparison
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open CategoryTheory.Langlands

theorem canopyFromEuclidean (h : EuclideanBasic) : CanopyBasic := by
  exact @Branching.Arithmetic.canopy placementAPI gaugeAPI widthAPI curvatureAPI extensionAPI
    singleWitnessAPI h

theorem canopyAdelic_of_basic (h : CanopyBasic) : CanopyAdelic := by
  have := towerAPI
  intro E _ _ _ ι
  have : Nonempty (Canopy E ι (Fin 3)) := ⟨0⟩
  exact (h E ι).adelic

end OAI.NumberTheory.Langlands.Tensor
