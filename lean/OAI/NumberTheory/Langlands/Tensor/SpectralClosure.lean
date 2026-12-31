module

public import OAI.NumberTheory.Langlands.Tensor.Spectral
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure

namespace OAI.NumberTheory.Langlands.Tensor

public theorem spectralGeometry : SpectralGeometry := by
  exact @SpectralGeometry.from_api spectrumAPI upgradeAPI extensionAPI curvatureAPI placementAPI widthAPI

end OAI.NumberTheory.Langlands.Tensor
