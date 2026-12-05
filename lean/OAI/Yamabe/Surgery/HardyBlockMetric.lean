module

public import OAI.Yamabe.Surgery.BlockPoint.PantsProducts
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.GeometryData

namespace OAI

/-!
# Crude pointwise metric bound on blocks
-/

@[expose] public section
namespace Yamabe.Surgery

open Manifolds

/-- Cost to move along one pants factor. Only an upper bound, and
no improvement over inverse cuff depth even along angular directions. -/
structure HardyPoint (C : ℝ) (x : BlockPoint) (g : Gram ((ℝ × ℝ) × (ℝ × ℝ))) : Prop where
  fst (v : ℝ × ℝ) :
    x.coordinates.1.boundary ^ 2 * g (v,0) (v,0) ≤ C * Pants.metric x.coordinates.1 v v
  snd (v : ℝ × ℝ) :
    x.coordinates.2.boundary ^ 2 * g (0,v) (0,v) ≤ C * Pants.metric x.coordinates.2 v v

end Yamabe.Surgery

end

end OAI
