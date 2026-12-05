module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.EnergyHypotheses

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

/-- Geometric input on the exterior of a stage for localized estimates. -/
structure Surgery (s : CountTransfer) (b : HybridGeometry s.exterior) (A C ε e t : ℝ) : Prop where
  compatible : s.Compatible
  good : b.Regular s.exteriorOrientation
  bound : b.Bound A C
  strong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e
  associatedEquation : b.AssociatedEquation s.exteriorOrientation s.exteriorBundle.bundle s.exteriorEquation A t
  clean : ∀ x ∈ s.exteriorCollar.range, b.σ x = 0
  clamp : s.clamp = fun _ z => Energy.regularOrbitIntegral b s.exteriorEquation z - ε

end Yamabe.Localization.Seam

end

end

end OAI
