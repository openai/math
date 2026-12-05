module
public import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.BundleTangentProduct
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-! Mixed component of curvature in temporal gauge. -/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [RegularModel X 1] [RegularModel X 2]
  {A : Connection (X × ℝ) G} {x : X} {t : ℝ} {s : Set X} {I : Set ℝ}

omit [RegularModel X 2] in
theorem temporal
    (hx : x ∈ s) (ht : t ∈ I) (hs : UniqueDiffOnLeaves s) (hI : UniqueDiffOnLeaves I)
    (hA : ((tangentBundle (X × ℝ)).hom 1).SmoothSectionWithin 1 A (s ×ˢ I) (x,t))
    (h : ∀ᶠ z in 𝓝[s ×ˢ I] (x,t), A z (0,1) = 0) (v : E) :
    SmoothWithin 1 (fun t => A (x,t) (v,0)) I t ∧
    HasDerivWithinAt (fun t => A (x,t) (v,0))
      ((1 : Bundle (X × ℝ) G).curvatureWithin A (s ×ˢ I) (x,t) ![(0,1), (v,0)]) I t := by
  have hz : (x,t) ∈ s ×ˢ I := ⟨hx, ht⟩
  rw [one_curvatureWithin_apply, exteriorDerivativeWithin_of1_apply hz (hs.prod hI) hA, h.self_of_nhdsWithin hz, map_zero]
  have he :
      (fun z => A z ((tangentBundle _).frame (x,t) z (0,1))) =ᶠ[𝓝[s ×ˢ I] (x,t)] (fun _ => 0) := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (chartSource_mem (x,t))] with z hz hy
    rw [tangentBundle_frame_prod hy, tangentBundle_self]
    simpa using hz
  rw [diffWithin_congr hz he, diffWithin_const]
  simp only [zero_apply, sub_zero, add_zero]
  let b := fun z => A z ((tangentBundle _).frame (x,t) z (v,0))
  have hb : SmoothWithin 1 b (s ×ˢ I) (x,t) := hA.smoothWithin.clm_apply (smoothWithin_const (y := (v,0)))
  have eq : (fun t => A (x,t) (v,0)) = b ∘ (fun t => (x,t)) := by
    funext u
    have hm : (x,u) ∈ chartSource (x,t) := by
      rw [chartSource_prod]
      exact ⟨mem_of_mem_nhds (chartSource_mem x), by simp [chartSource_selfModel]⟩
    unfold Function.comp b
    rw [tangentBundle_frame_prod hm]
    simp
  have hi : SmoothWithin 1 (fun t => (x,t)) I t := smoothWithin_const.prodMk smoothWithin_id
  have hm : MapsTo (fun t => (x,t)) I (s ×ˢ I) := fun _ hu => ⟨hx,hu⟩
  rw [eq]
  have hbi := hb.comp hi hm
  refine ⟨hbi, ?_⟩
  have hd := (hbi.contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← diffWithin_selfModel, diffWithin_comp ht hI hb hi hm,
    diffWithin_inr ht hI] at hd
  exact hd.hasDerivWithinAt

end Yamabe.Manifolds.Bundle

end

end

end OAI
