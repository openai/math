module
public import OAI.Yamabe.Monopole.RotationGroup
public import OAI.Yamabe.TorusCap.Hexagonal.Frame
public import OAI.Yamabe.Manifolds.FramedBundle.Collar
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solder part of `StandardEquation`: the collar coframe is the common hex model.
Self-contained to reduce dependencies. -/
def StandardCoframe (t : Tube X Tor3) (S : FramedBundle X Tor3 SO4)
    (θ : X → TangentFiber X →L[ℝ] E4) : Prop :=
  ∀ z ∈ t.domain, θ (t.embedding z) ∘L diffWithin t.embedding t.domain z =
    SO4.mat (S.frame z) ∘L Hexagonal.frame z

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
