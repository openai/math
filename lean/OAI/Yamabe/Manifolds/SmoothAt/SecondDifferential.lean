module

import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
public import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap

namespace OAI

/-!
# Second differential in centered coordinates
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ∞} {s : Set X} {x : X}

variable {f : X → Y}

section
variable [RegularModel X 1] [RegularModel Y 1]

theorem SmoothWithin.diffWithin_tangentBundle_hessian (hf : SmoothWithin 1 f s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) :
    diffWithin (fun y =>
      (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diffWithin f s y)) s x =
    fderivWithin ℝ (fderivWithin ℝ (coord (f x) ∘ f ∘ inverseCoord x) (leafTargetOn x s))
      (leafTargetOn x s) (coord x x) := by
  rw [diffWithin]
  refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ (mem_leafTargetOn hx)
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_invcoordOn x s).eventually hf.eventually,
    (tendsto_invcoordOn x s).eventually
      (hf.continuousWithinAt.eventually (chartSource_mem (f x)))] with z hz hfz hb
  dsimp only [Function.comp_apply]
  have ha := mapsTo_inverseCoord x (leafTargetOn_subset x s hz)
  rw [hfz.diffWithin_tangentBundle (mapsTo_invcoordOn x s hz) hs ha.1 hb,
    show fullChart x (inverseCoord x z) = ((fullChart x x).1, z) from
      Prod.ext ha.2 (coord_inverseCoord (leafTargetOn_subset x s hz)),
    diffWithin_param, diffWithin_selfModel]
  dsimp only [Prod.fst, Prod.snd]
  rw [chartImageOn_slice]
  rfl

theorem SmoothAt.diff_tangentBundle_hessian (hf : SmoothAt 1 f x) (hi : Inside x) :
    diff (fun y => (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diff f y)) x =
    fderiv ℝ (fderiv ℝ (coord (f x) ∘ f ∘ inverseCoord x)) (coord x x) := by
  rw [diff, diff, SmoothWithin.diffWithin_tangentBundle_hessian hf (mem_univ _) uniqueDiffOnLeaves_univ, leafTargetOn_univ,
    fderivWithin_of_mem_nhds hi]
  apply EventuallyEq.fderiv_eq
  filter_upwards [eventually_mem_nhds_iff.mpr hi] with z hz
  exact fderivWithin_of_mem_nhds hz

end

theorem diff_tangentBundle_hessian [RegularModel X 1] {f : X → F} (hf : SmoothAt 1 f x)
    (hi : Inside x) :
    diff (fun y => (diff f y).comp ((tangentBundle X).frame x y).toContinuousLinearMap) x =
    fderiv ℝ (fderiv ℝ (f ∘ inverseCoord x)) (coord x x) := by
  have h := hf.diff_tangentBundle_hessian hi
  rw [tangentBundle_self] at h
  exact h

private theorem symm {g : E → F} {s : Set E} {x : E}
    (hg : SmoothWithin 2 g s x) (hx : x ∈ s) (hs : UniqueDiffOn ℝ s) :
    IsSymmSndFDerivWithinAt ℝ g s x := by
  have hg' : SmoothWithin 2 (fun p => g p.2) (Prod.snd ⁻¹' s) (x,x) :=
    hg.comp_of_eq smoothWithin_snd (fun _ h => h) rfl
  exact hg'.isSymmSndFDerivWithinAt_right le_rfl hs hx

variable [RegularModel X 2] [RegularModel Y 2]

theorem SmoothWithin.isSymmDiffWithin (hf : SmoothWithin 2 f s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (u v : E) :
    diffWithin (fun y =>
      (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diffWithin f s y)) s x u v =
    diffWithin (fun y =>
      (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diffWithin f s y)) s x v u := by
  rw [(hf.of_le (show 1 ≤ (2:ℕ∞) by decide)).diffWithin_tangentBundle_hessian hx hs]
  exact symm hf.inChart (mem_leafTargetOn hx) (hs.uniqueDiffOn_leafTargetOn x) u v

theorem SmoothAt.isSymmDiff (hf : SmoothAt 2 f x) (u v : E) :
    diff (fun y => (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diff f y)) x u v =
    diff (fun y => (((tangentBundle X).frame x y).arrowCongr ((tangentBundle Y).frame (f x) (f y))).symm (diff f y)) x v u :=
  SmoothWithin.isSymmDiffWithin hf (mem_univ _) uniqueDiffOnLeaves_univ u v

end Yamabe.Manifolds

end

end

end OAI
