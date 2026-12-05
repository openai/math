module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence

namespace OAI

/-! Near-seam convergence. -/

@[expose] public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.TorusCap.Boundary.TemporalGauge

open Manifolds Monopole Filter

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth convergence up to the seam, in local gauges fixing the seam. -/
def SeamConv (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    {I : Type} (l : Filter I) (n : ℕ∞) (z : I → Configuration X) : Prop :=
  ∃ (V : Set X) (g : I → X → SpinGaugeGroup) (z₀ : Configuration X),
    IsOpen V ∧ t.seam ⊆ V ∧ V ⊆ t.range ∧
    (∀ᶠ i in l, B.bundle.GaugeOn B.bundle n (g i) V ∧
      (∀ y, g i (t.centralSlice y) = 1) ∧ B.bundle.SmoothConfigOn ⊤ (B.bundle.act B.bundle (g i) (z i)) V) ∧
    B.bundle.ConfigConvergesOn l ⊤ (fun i => B.bundle.act B.bundle (g i) (z i)) z₀ V

end Yamabe.TorusCap.Boundary.TemporalGauge

end

end OAI
