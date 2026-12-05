module

public import OAI.Yamabe.Monopole.SpinLie
public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction

namespace OAI

/-! SO(4) axis representation. -/

@[expose] public noncomputable section

namespace Yamabe.Monopole.SO4
open Manifolds

@[reducible] instance : OrthogonalAction SO4 E4 where
  hom := gl
  iso R x y := (val R).inner_map_map x y

lemma axes_eq : OrthogonalAction.rot SO4 E4 = gl := rfl

end Yamabe.Monopole.SO4

end

end OAI
