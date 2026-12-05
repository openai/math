module

public import OAI.Yamabe.PairedFillings.TorusBoundary
public import OAI.Yamabe.Localization.CapReplacementDef
public import OAI.Yamabe.Localization.GeometricInequalities
public import OAI.Yamabe.Localization.InitialCore
public import OAI.Yamabe.Localization.CoreGeometry
public import OAI.Yamabe.Localization.TorusAnnulus

/-! A path of metrics and almost-Kähler data starts at the calibrated model and ends with product geometry near the surgery torus. The hypotheses control energy and core holonomy along this path. -/

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section

open Set

namespace Yamabe.Localization

/-- Geometric input to the localization theorem. -/
structure GeometryPath (s : PairedFillings) (coreModel : Holonomy.CoreModel) (B ν C R e : ℝ)
    extends InitialCapMatching s where
  scale : ℝ → ℝ
  continuous_scale : Continuous scale
  small (t : ℝ) : scale t ∈ Ioc 0 (Real.exp (-1.01 * R))
  bound (t : ℝ) : (b₂ t).Bound B C
  strong (t : ℝ) : (b₂ t).GeometricEstimates ν C (scale t) e
  exact_zero : (b₂ 0).FullyCalibrated ν C (scale 0) e
  flat : (b₂ 1).VanishingTransitionMarker ν C (scale 1) e
  initialCore : InitialSolution.InitialCore (s.orientation .old) (b₂ 0) (s.glue .old).right (capFrame 0)
  coreHolonomy (t : ℝ) : Holonomy.CoreHolonomy coreModel R (t < 3 / 4)
    (s.orientation .old) (b₂ t) (s.glue .old).right (capFrame t)
  annulus : Holonomy.ExteriorHolonomy (s.orientation .old) (b₂ 1) R (s.glue .old).tube

end Yamabe.Localization

end

end OAI
