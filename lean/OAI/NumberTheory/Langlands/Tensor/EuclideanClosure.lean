module

public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight
public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
import OAI.NumberTheory.Langlands.Tensor.HeightProofFinal
import OAI.NumberTheory.Langlands.Tensor.ModularClosure
import OAI.NumberTheory.Langlands.Tensor.PoweringClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure
import OAI.NumberTheory.Langlands.Tensor.FlatsClosure
import OAI.NumberTheory.Langlands.Tensor.MinimalClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.CalibrationClosure
import OAI.NumberTheory.Langlands.Tensor.TowerClosure
import OAI.Geometry.Langlands.EF.Closure

/-!
# Assembly of Euclidean existence proofs (P1)
-/

namespace OAI.NumberTheory.Langlands.Tensor

open Geometry.Langlands

public theorem euclideanHeight : EuclideanHeight := by
  exact @euclideanHeight_of_rational spectrumAPI modularAPI poweringAPI extensionAPI
    modularExtensionAPI curvatureAPI placementAPI modularMinimalAPI flatsAPI
    EF.rational

public theorem euclideanBasic : EuclideanBasic := by
  exact @euclideanBasic_of_height calibrationAPI euclideanHeight

public theorem euclideanAdelic : EuclideanAdelic := by
  exact towerAPI.euclidean euclideanBasic

end OAI.NumberTheory.Langlands.Tensor
