module
public import OAI.Yamabe.TorusCap.FourierBase
import OAI.Yamabe.TorusCap.FourierExpansion

namespace OAI

/-!
Full tangential traces and the tangential gradient on the boundary three-torus.
-/

noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 8

namespace FullTrace.FourierCoordinates

public theorem eval_normal (u : FullTrace) (y) : (normal u).eval y = (u.eval y).normal := by
  simp [normal, Modes.eval_map TangentialTrace.ord]

public theorem eval_tan (u : FullTrace) (y) : tan u y = (u.eval y).tan := by
  simp [tan, Modes.eval_map TangentialTrace.ord]

public theorem eval_ofNormal (u) (y) : (ofNormal u).eval y = BoundaryFiber.ofNormal (u.eval y) := by
  simp [ofNormal, Modes.eval_map TangentialTrace.ord]

public theorem eval_ofTan (u) (y) : (ofTan u).eval y = BoundaryFiber.ofTan (u y) := by
  simp [ofTan, Modes.eval_map TangentialTrace.ord]

public theorem eval_reflect (u) (y) :
    (reflect u).eval y = BoundaryFiber.reflect (u.eval y) := by
  simp [reflect, Modes.eval_map TangentialTrace.ord]

public theorem tan_ofTan (u) : tan (ofTan u) = u :=
  TangentialTrace.ext fun y => by simp [eval_tan, eval_ofTan]

public theorem tan_reflect (u) : tan (reflect u) = tan u :=
  TangentialTrace.ext fun y => by simp [eval_tan, eval_reflect]

public theorem reflect_ofTan (u) : reflect (ofTan u) = ofTan u := by
  apply Modes.eval_injective TangentialTrace.ord
  funext y
  simp [eval_reflect, eval_ofTan]

public theorem reflect_eq (u : FullTrace) : reflect u = ofTan (tan u) + ofTan (tan u) - u := by
  apply eq_sub_iff_add_eq.mpr
  apply Modes.eval_injective TangentialTrace.ord
  funext y
  rw [Modes.eval_add TangentialTrace.ord, Modes.eval_add TangentialTrace.ord, Pi.add_apply, Pi.add_apply,
    eval_reflect, eval_ofTan, eval_tan]
  exact BoundaryFiber.ext (by simp) (by simp)

end FullTrace.FourierCoordinates

namespace TangentialTrace.FourierCoordinates

public theorem grad_a (t) (ξ) (i) (y) :
    (grad t ξ y).connection i = sliceDerivative i ξ.eval y + GaugeAlgebra.bracket ((flatReference t).connection i) (ξ.eval y) :=
  (isGrad_grad t ξ y).1 i

public theorem grad_v (t) (ξ) (y) : (grad t ξ y).spinor = 0 :=
  (isGrad_grad t ξ y).2

end TangentialTrace.FourierCoordinates

end Yamabe.TorusCap

end
end OAI

namespace OAI

/-! Pointwise identities for the full trace and tangential gradient. -/

public section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

namespace FullTrace

theorem eval_normal (u : FullTrace) (y) : (normal u).eval y = (u.eval y).normal :=
  FourierCoordinates.eval_normal u y

theorem eval_tan (u : FullTrace) (y) : tan u y = (u.eval y).tan :=
  FourierCoordinates.eval_tan u y

theorem eval_ofNormal (u) (y) : (ofNormal u).eval y = BoundaryFiber.ofNormal (u.eval y) :=
  FourierCoordinates.eval_ofNormal u y

theorem eval_ofTan (u) (y) : (ofTan u).eval y = BoundaryFiber.ofTan (u y) :=
  FourierCoordinates.eval_ofTan u y

theorem eval_reflect (u) (y) : (reflect u).eval y = BoundaryFiber.reflect (u.eval y) :=
  FourierCoordinates.eval_reflect u y

theorem tan_ofTan (u) : tan (ofTan u) = u :=
  FourierCoordinates.tan_ofTan u

theorem tan_reflect (u) : tan (reflect u) = tan u :=
  FourierCoordinates.tan_reflect u

theorem reflect_ofTan (u) : reflect (ofTan u) = ofTan u :=
  FourierCoordinates.reflect_ofTan u

theorem reflect_eq (u : FullTrace) : reflect u = ofTan (tan u) + ofTan (tan u) - u :=
  FourierCoordinates.reflect_eq u

end FullTrace

namespace TangentialTrace

theorem grad_a (t) (ξ) (i) (y) :
    (grad t ξ y).connection i = sliceDerivative i ξ.eval y + GaugeAlgebra.bracket ((flatReference t).connection i) (ξ.eval y) :=
  FourierCoordinates.grad_a t ξ i y

theorem grad_v (t) (ξ) (y) : (grad t ξ y).spinor = 0 :=
  FourierCoordinates.grad_v t ξ y

end TangentialTrace

end Yamabe.TorusCap

end

end OAI
