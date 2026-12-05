module
public import Mathlib.Topology.Order.LocalExtr
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation
open Manifolds Monopole Topology Filter

variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]

/-- Uniform spinor bound at local maxima where the unperturbed equation holds near the point. -/
def UniformMaximumBound (P : Bundle X SO4) (q : ℝ → Equation X) : Prop :=
  ∃ C : ℝ, ∀ (t : ℝ) (B : Bundle X SpinGaugeGroup) (z : Configuration X),
    B.Regular ⊤ → B.rotationBundle = P → B.SmoothConfig ⊤ z → ∀ x : X,
      (∀ᶠ y in 𝓝 x, (q t).operator B z y = 0) →
      IsLocalMax (fun y => ‖z.v y‖) x → ‖z.v x‖ ≤ C

end Yamabe.Continuation

end

end

end OAI
