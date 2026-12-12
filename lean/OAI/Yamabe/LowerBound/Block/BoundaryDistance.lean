module

public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
import OAI.Yamabe.Surgery.Pants.CollarTopology

/-!
Boundary depth on the pair of blocks and the associated collar.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.LowerBound.Block

open Set Surgery BlockPoint
open Pants (boundary)

/-- Minimum of the two boundary coordinates. -/
def depth (x : BlockPoint) : ℝ :=
  min (boundary x.coordinates.1) (boundary x.coordinates.2)

/-- Thickening of the closed blocks. -/
def thickenedCore (ε : ℝ) : Set BlockPoint :=
  {x | -ε ≤ depth x}

theorem continuous_depth : Continuous depth :=
  (Pants.continuous_boundary.comp continuous_coordinates.fst).min
    (Pants.continuous_boundary.comp continuous_coordinates.snd)

theorem depth_nonneg {x : BlockPoint} : 0 ≤ depth x ↔ x ∈ core := by
  rw [depth, le_min_iff, mem_core, Pants.core_boundary, Pants.core_boundary]

theorem depth_pos {x : BlockPoint} : 0 < depth x ↔ x ∈ interior core := by
  rw [depth, lt_min_iff, mem_interior, Pants.interior_boundary, Pants.interior_boundary]

end Yamabe.LowerBound.Block

end

end OAI
