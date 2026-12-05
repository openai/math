module

public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Manifolds.FilterLimit.Space

namespace OAI

/-!
# Smooth convergence of configurations

Wrappers around Manifolds.FilterLimit regularity within a fixed domain.
The frame bundle is fixed across each sequence.
-/

@[expose] public section

namespace Yamabe.Manifolds.Bundle
open Monopole Filter Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type}

/-- Convergence of configurations on s, in derivatives up to order n. -/
def ConfigConvergesOn (B : Bundle X SpinGaugeGroup) (l : Filter I) (n : ℕ∞)
    (z : I → Configuration X) (z₀ : Configuration X) (s : Set X) : Prop :=
  ∀ x ∈ s, (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfigWithin n
    (FilterLimit.extend₂ z z₀) (Prod.snd ⁻¹' s) (.limitPoint, x)

/-- Global smooth convergence of configurations. -/
abbrev ConfigConverges (B : Bundle X SpinGaugeGroup) (l : Filter I) (n : ℕ∞)
    (z : I → Configuration X) (z₀ : Configuration X) : Prop :=
  B.ConfigConvergesOn l n z z₀ univ

/-- Convergence of bundle isomorphisms. -/
def MapConvergesOn (B C : Bundle X SpinGaugeGroup) (l : Filter I) (n : ℕ∞)
    (u : I → X → SpinGaugeGroup) (u₀ : X → SpinGaugeGroup) (s : Set X) : Prop :=
  ∀ x ∈ s, (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothBundleMapWithin (C.pull Prod.snd) n
    (FilterLimit.extend₂ u u₀) (Prod.snd ⁻¹' s) (.limitPoint, x)

end Yamabe.Manifolds.Bundle

end

end OAI
