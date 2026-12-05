module
public import OAI.Yamabe.Monopole.ChiralAction

namespace OAI

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

/-- Joint faithfulness of the rotation and positive chiral actions. -/
theorem rot_pos_ext {x y : SpinGaugeGroup} (hr : rot x = rot y) (hp : pos x = pos y) : x = y := by
  have h : rot (x / y) = 1 := by rw [map_div, hr, div_self']
  have e : vert (x / y) = 1 := by
    apply Spinor.gauge_injective
    rw [← pos_of_rot_eq_one h, map_div, hp, div_self', map_one]
  apply div_eq_one.mp
  rw [← gauge_vert_of_rot_eq_one h, e, map_one]

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
