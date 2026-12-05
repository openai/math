module
public import OAI.Yamabe.Monopole.ConfigurationJoin
public import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-! # Curvature of combined connection -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X 2] {B : Bundle X SpinGaugeGroup} {s : Set X} {x : X}

theorem curvatureWithin_rotationBundle_adjointGaugeBundle {D : Connection X SpinGaugeGroup}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin 2 s x) (hD : B.SmoothConnectionWithin 1 D s x) :
    B.curvatureWithin D s x =
      (B.rotationBundle.curvatureWithin (Connection.push SpinGaugeGroup.rot D) s x).prod
        (B.adjointGaugeBundle.curvatureWithin (Connection.push SpinGaugeGroup.adj D) s x) := by
  unfold rotationBundle adjointGaugeBundle
  rw [curvatureWithin_push _ hx hs hB hD, curvatureWithin_push _ hx hs hB hD, SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]
  rfl

theorem curvatureWithin_joinConn {α : Connection X SO4} {A : Connection X AdjointGaugeGroup}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin 2 s x) (hα : B.rotationBundle.SmoothConnectionWithin 1 α s x) (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) :
    B.curvatureWithin (joinConn α A) s x =
      (B.rotationBundle.curvatureWithin α s x).prod (B.adjointGaugeBundle.curvatureWithin A s x) := by
  rw [curvatureWithin_rotationBundle_adjointGaugeBundle hx hs hB (hα.joinConn hA hx hs (hB.of_le (by decide))),
      push_rot_joinConn, push_adj_joinConn]

end Yamabe.Manifolds.Bundle

end

end OAI
