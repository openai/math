module
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
public import OAI.Yamabe.Surgery.Pants.GeometryData

namespace OAI

/-!
# Block area

This form is symplectic on each ambient block. It will descend with
signs to the block manifold via the seam transitions.
-/

public section
noncomputable section
namespace Yamabe.Surgery.BlockPoint

open Manifolds

@[expose] def area (z : BlockPoint) : Alternating ((ℝ × ℝ) × (ℝ × ℝ)) ℝ 2 :=
  productArea (Pants.area z.coordinates.1) (Pants.area z.coordinates.2)

theorem area_eq (z : BlockPoint) :
    area z = productArea (Pants.area z.coordinates.1) (Pants.area z.coordinates.2) := rfl

end Yamabe.Surgery.BlockPoint

end

end

end OAI
