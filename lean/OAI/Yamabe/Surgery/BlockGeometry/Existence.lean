module
public import OAI.Yamabe.Surgery.BlockGeometry.Compatibility
public import OAI.Yamabe.Surgery.ArcTorus.RestorationBand
import OAI.Yamabe.Surgery.BlockGeometry.Assembly

namespace OAI

namespace Yamabe.Surgery.BlockGeometry
open Filter

/-- Existence of the assembled block package. -/
public theorem exists_pack : ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η →
    ∀ S : ℝ, 100 ≤ S →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ R in atTop, ∃ w : BlockFamily, UniformBounds B C η S R radius w ∧ ArcTorus.PreBand S R w :=
  block_construction

end Yamabe.Surgery.BlockGeometry

end OAI
