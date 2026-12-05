module
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.FilterLimit.Space
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle.ConfigConvergence

open Monopole Filter Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {P : Type} [TopologicalSpace P]
open scoped LieCharts

private theorem gaugeWithin_param
    {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (B C : Bundle X G) (u : Param P × X → G) (A : Connection (Param P × X) G)
    (s : Set X) (p : Param P) (x : X) :
    (B.pull Prod.snd).gaugeWithin (C.pull Prod.snd) u A (Prod.snd ⁻¹' s) (p,x) =
      B.gaugeWithin C (u ∘ Prod.mk p) (A ∘ Prod.mk p) s x := by
  unfold gaugeWithin Lie.logDerivativeWithin
  rw [diffWithin_param]; rfl

private theorem actWithin_param
    (B C : Bundle X SpinGaugeGroup) (u : Param P × X → SpinGaugeGroup) (z : Configuration (Param P × X))
    (s : Set X) (p : Param P) (x : X) :
    ((B.pull Prod.snd).actWithin (C.pull Prod.snd) u z (Prod.snd ⁻¹' s)) (p,x) =
      B.actWithin C (u ∘ Prod.mk p) (z ∘ Prod.mk p) s x := by
  refine Prod.ext ?_ rfl
  exact without_expected_type gaugeWithin_param B.adjointGaugeBundle C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ u) z.A s p x

private theorem pullWithin_param (f : X → Y) (z : Configuration (Param P × Y))
    (s : Set X) (p : Param P) (x : X) :
    Configuration.pullW (Prod.map id f) z (Prod.snd ⁻¹' s) (p,x) =
      Configuration.pullW f (z ∘ Prod.mk p) s x := by
  refine Prod.ext ?_ rfl
  change z.A (p,f x) ∘L diffWithin (Prod.map id f) (Prod.snd ⁻¹' s) (p,x) = _
  rw [diffWithin_param]
  rfl

end

variable {I : Type} (l : Filter I)

theorem extend_actWithin
    (B C : Bundle X SpinGaugeGroup) (u : I → X → SpinGaugeGroup) (u₀ : X → SpinGaugeGroup)
    (z : I → Configuration X) (z₀ : Configuration X)
    (s : Set X) :
    FilterLimit.extend₂ (fun i => B.actWithin C (u i) (z i) s) (B.actWithin C u₀ z₀ s) =
      (B.pull (Prod.snd : FilterLimit l × X → X)).actWithin (C.pull Prod.snd)
        (FilterLimit.extend₂ u u₀) (FilterLimit.extend₂ z z₀) (Prod.snd ⁻¹' s) := by
  funext ⟨p,x⟩
  rw [actWithin_param]
  cases p <;> rfl

theorem extend_pullWithin
    (f : X → Y) (z : I → Configuration Y) (z₀ : Configuration Y)
    (s : Set X) :
    FilterLimit.extend₂ (l := l) (fun i => Configuration.pullW f (z i) s) (Configuration.pullW f z₀ s) =
      Configuration.pullW (Prod.map id f) (FilterLimit.extend₂ z z₀) (Prod.snd ⁻¹' s) := by
  funext ⟨p,x⟩
  rw [pullWithin_param]
  cases p <;> rfl

end Yamabe.Manifolds.Bundle.ConfigConvergence

end

end OAI
