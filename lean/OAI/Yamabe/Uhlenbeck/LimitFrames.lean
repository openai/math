module

public import OAI.Yamabe.Uhlenbeck.LeafRemoval
public import OAI.Yamabe.Monopole.Pullback

namespace OAI

/-!
Limiting frames record the regularity needed to extend solutions from a dense open subset.
-/

@[expose] public section

namespace Yamabe.Uhlenbeck.Compactness
open Manifolds Monopole Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Existence of a limiting frame. A gauge k near x on u sends the
configuration to the restriction of a smooth one, and is compatible
with the given center frame for rotations. -/
def LimitFrame (B : Bundle X SpinGaugeGroup) (z : Configuration X) (u : Set X) (x : X) : Prop :=
  ∃ (k : X → SpinGaugeGroup) (z' : Configuration X), (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ z' x ∧
    ∀ᶠ a in 𝓝[u] x, B.SmoothBundleMapAt 1 ⊤ k a ∧
      SpinGaugeGroup.rot (k a) = (B.rotationBundle.frame x a)⁻¹ ∧
      B.act 1 k z a = z' a

/-- Existence of a limiting frame, including the auxiliary probe field. -/
def AugmentedLimitFrame (B : Bundle X SpinGaugeGroup) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (z : Configuration X) (y : X → W) (u : Set X) (x : X) : Prop :=
  ∃ (k : X → SpinGaugeGroup) (z' : Configuration X) (y' : X → W), (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ z' x ∧
    SmoothAt ⊤ y' x ∧
    ∀ᶠ a in 𝓝[u] x, B.SmoothBundleMapAt 1 ⊤ k a ∧
      SpinGaugeGroup.rot (k a) = (B.rotationBundle.frame x a)⁻¹ ∧
      B.act 1 k z a = z' a ∧
      ρ (k a) (y a) = y' a

end Yamabe.Uhlenbeck.Compactness

end

end OAI
