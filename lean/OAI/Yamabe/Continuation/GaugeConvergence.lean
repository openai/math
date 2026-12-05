module

public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.FilterLimit.Space

namespace OAI

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Set Filter

namespace Yamabe.Continuation.PerturbedEquations.Compactness
open Manifolds Monopole

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth gauge convergence on compacta away from `D`. The gauges may
depend on the compactum, as may the leafwise-smooth extension `d`. -/
def GaugeConvergenceOff {I : Type} (l : Filter I)
    (B : I → Bundle X SpinGaugeGroup) (z : I → Configuration X) (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X)
    (D : Set X) : Prop :=
  ∀ (K : Set X), IsCompact K → K ⊆ Dᶜ →
    ∃ (U : Set X) (V : Set (FilterLimit l)) (d : Configuration (FilterLimit l × X)),
      K ⊆ U ∧ IsOpen U ∧ FilterLimit.limitPoint ∈ V ∧ IsOpen V ∧
      EqOn (fun x => d (.limitPoint, x)) z₀ U ∧
      (B₀.pull Prod.snd).SmoothConfigOn ⊤ d (V ×ˢ U) ∧
      ∀ᶠ i in l, ∃ u : X → SpinGaugeGroup,
        (B i).SmoothBundleMapOn B₀ ⊤ u U ∧ (∀ x, SpinGaugeGroup.rot (u x) = 1) ∧
        EqOn ((B i).act B₀ u (z i)) (fun x => d (.at i, x)) U

end Yamabe.Continuation.PerturbedEquations.Compactness

end

end OAI
