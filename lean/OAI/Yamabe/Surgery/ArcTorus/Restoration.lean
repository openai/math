module

public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
import OAI.Yamabe.Surgery.ArcTorus.UniformRestoration

namespace OAI

namespace Yamabe.Surgery.ArcTorus
open Filter

/-- Pre-twist block geometry with the exact hyperbolic arc band restored. -/
public theorem exists_restored :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∃ S : ℝ, 100 ≤ S ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ R in atTop, ∃ w, BlockGeometry.UniformBounds B C η S R radius w ∧ PostBand S R w :=
  Restoration.exists_restored_calibration

end Yamabe.Surgery.ArcTorus

end OAI
