module

public import OAI.Yamabe.TorusCap.SpectrumFiniteProjections
public import OAI.Yamabe.TorusCap.TangentialTrace.Components
public import OAI.Yamabe.TorusCap.FourierBlockData

namespace OAI

/-!
# Block projections of physical trace splitting
-/

namespace Yamabe.TorusCap
public noncomputable section

namespace Spectrum

variable {T F : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

@[expose] def band [FiniteDimensional ℝ T] [FiniteDimensional ℝ F]
    (b : T →L[ℝ] T) (a : F →L[ℝ] F) (j : T →L[ℝ] F) (h : F →L[ℝ] T) :
    TangentialTrace.SpectralComponent → T →L[ℝ] T
  | .positive => spectralProjection b (Set.Ioi 0)
  | .negative => spectralProjection b (Set.Iio 0)
  | .low => h ∘L spectralProjection a {0} ∘L j
  | .longitudinal => spectralProjection b {0} - h ∘L spectralProjection a {0} ∘L j

end Spectrum

open Monopole Sobolev

@[expose] def TangentialTrace.projectionBand (t : TorusAngles) (s : TangentialTrace.SpectralComponent) (k) :=
  Spectrum.band (hessianBlock t k) (BoundaryFiber.hessianBlock t k)
    (CoefficientPair.map BoundaryFiber.ofTan) (CoefficientPair.map BoundaryFiber.tanL) s

end
end Yamabe.TorusCap

end OAI
