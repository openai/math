module
public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
public import OAI.Yamabe.Degree.FamilyContinuity

namespace OAI

/-!
# Parametrized equations

Joint smoothness with parameters, in the extendible sense of Manifolds, is enough
for continuity in parameters of the Banach vertical derivative.
-/
set_option autoImplicit false

public section
namespace Yamabe.Degree
open Manifolds

variable {P X Y : Type*} [TopologicalSpace P] [Space P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : P → X → Y} {p : P} {x : X}

theorem SmoothFamilyAt.of_smoothAt (h : SmoothAt ⊤ (fun z : P × X => f z.1 z.2) (p, x)) :
    SmoothFamilyAt f p x := by
  refine ⟨?_, h.continuousAt,
    (h.fderiv_right (m := ⊤) le_top).continuousAt⟩
  have ha : SmoothAt ⊤ (fun w => (p,w)) x := (smooth_const.prodMk smooth_id).smoothAt
  exact (h.comp ha).contDiffAt

theorem SmoothFamilyAt.of_smooth (h : Smooth ⊤ (fun z : P × X => f z.1 z.2)) :
    SmoothFamilyAt f p x :=
  .of_smoothAt h.smoothAt

end Yamabe.Degree

end

end OAI
