module

public import OAI.Yamabe.Manifolds.ChartCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.Yamabe.Manifolds.Continue.PathPropagation

namespace OAI

/-!
Constancy of a map on a convex domain from vanishing of its derivative.
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X E F : Type*} [TopologicalSpace X] [Space X] [Model X F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel X 1]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diffWithin_zero_const {s t : Set E} {f : E → X}
    (hc : Convex ℝ t) (ht : t ⊆ s) (hu : UniqueDiffOnLeaves s)
    (hf : ∀ x ∈ t, SmoothWithin 1 f s x)
    (hd : ∀ x ∈ t, diffWithin f s x = 0)
    {x y : E} (hx : x ∈ t) (hy : y ∈ t) : f x = f y := by
  refine Continue.pairs hc.isPreconnected (R := fun x y => f x = f y)
    (fun _ _ _ _ _ _ => Eq.trans) ?_ hx hy
  intro p hp
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hf p hp).continuousWithinAt.mono ht) (chartSource_mem (f p)))
  have D q (hq : q ∈ Metric.ball p r ∩ t) :
      HasFDerivWithinAt (coord (f p) ∘ f) (0 : E →L[ℝ] F) (Metric.ball p r ∩ t) q := by
    have hj : SmoothAt 1 (coord (f p)) (f q) := smoothAt_coord (hm hq)
    have e := diffWithin_comp_smoothAt (ht hq.2) hu hj (hf q hq.2)
    rw [hd q hq.2, ContinuousLinearMap.comp_zero, diffWithin_selfModel] at e
    have h :=
      ((hj.comp_smoothWithin (hf q hq.2)).contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [e] at h
    exact h.mono (inter_subset_right.trans ht)

  filter_upwards [((hf p hp).mono ht).eventually_leaf,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p hr)] with q hl hq
  rw [inter_comm] at hq
  have e := ((convex_ball p r).inter hc).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := 0) D (by simp) ⟨Metric.mem_ball_self hr,hp⟩ hq
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Function.comp_apply, Function.comp_apply] at e
  have eq : f q = f p := calc
    _ = inverseCoord (f p) (coord (f p) (f q)) := (inverseCoord_coord (hm hq) (hl (Unparameterized.leaf ..))).symm
    _ = f p := by rw [e, inverseCoord_coord_self]
  exact ⟨eq.symm,eq⟩

end Yamabe.Manifolds

end

end OAI
