module

public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
public import OAI.Yamabe.Surgery.Pants.SurfaceModel

namespace OAI

/-!
Smooth structure on the extended raw blocks, transported from
pairs of pants along the local homeomorphism forgetting the tag.
-/

public section
noncomputable section

namespace Yamabe.Surgery.BlockPoint
open Manifolds

instance : Space BlockPoint := .induced coordinates continuous_coordinates

instance : Model BlockPoint ((ℝ × ℝ) × (ℝ × ℝ)) where
  coord x y := coord x.coordinates y.coordinates
  fromCoords x p v := mk x.block (fromCoords x.coordinates p v)
  mark x y := mk x.block (Model.mark x.coordinates y.coordinates)

instance : Unparameterized BlockPoint := ⟨fun x y => Unparameterized.leaf x.coordinates y.coordinates⟩

end Yamabe.Surgery.BlockPoint

end

end

end OAI
