module

public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.OrthogonalAction.OrientationAction
import OAI.Yamabe.Fredholm.OrientationMaps

namespace OAI

/-! Orientation in a solder field: pointwise identities. -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}

open Yamabe.Fredholm

namespace OrthogonalAction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G U] [Oriented G U]

lemma pos_rot (o : LinearOrientation U) (g : G) :
    LinearOrientation.Pos o o (rot G U g).toContinuousLinearMap := by
  refine ⟨(rot G U g).bijective, ?_⟩
  unfold LinearOrientation.cmap
  rw [LinearOrientation.fmap_eq_iff]
  · change 0 < (rot G U g).toContinuousLinearMap.det
    rw [Oriented.det]; exact zero_lt_one
  · exact (rot G U g).bijective

lemma cmap_rot_comp (g : G) (A : V →L[ℝ] U) :
    LinearOrientation.cmap ((rot G U g).toContinuousLinearMap ∘L A) = LinearOrientation.cmap A := by
  let L := (rot G U g).toContinuousLinearMap.toLinearMap
  have hL : Function.Bijective L := (rot G U g).bijective
  change LinearOrientation.fmap (L.comp A.toLinearMap) = LinearOrientation.fmap A.toLinearMap
  by_cases h : Function.Bijective A.toLinearMap
  · ext o
    rw [LinearOrientation.fmap_comp_apply hL h]
    exact (pos_rot _ g).2
  · have h' : ¬ Function.Bijective (L.comp A.toLinearMap) :=
      fun hl => h ((hL.of_comp_iff' _).mp hl)
    rw [LinearOrientation.fmap, dite_eq_right h', LinearOrientation.fmap, dite_eq_right h]

end OrthogonalAction

namespace Solder

lemma cmap_orient (θ : Solder X (Rn d)) (x : X) :
    LinearOrientation.cmap (θ x) (θ.orient x) = LinearOrientation.coordinateOrientation d :=
  SignEquiv.apply_symm_apply _ _

lemma orient_eq_iff (θ : Solder X (Rn d)) (x : X) (o : LinearOrientation (TangentFiber X)) :
    θ.orient x = o ↔ LinearOrientation.cmap (θ x) o = LinearOrientation.coordinateOrientation d :=
  eq_comm.trans ((LinearOrientation.cmap _).eq_symm_apply)

lemma pos_orient (θ : Solder X (Rn d)) {x : X} (h : (θ x).IsInvertible) :
    LinearOrientation.Pos (θ.orient x) (LinearOrientation.coordinateOrientation d) (θ x) :=
  ⟨h.bijective, θ.cmap_orient _⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G (Rn d)]
lemma orient_rotate [OrthogonalAction.Oriented G (Rn d)] (θ : Solder X (Rn d)) (k : X → G) :
    (θ.rotate k).orient = θ.orient := by
  funext x
  rw [orient_eq_iff, rotate, OrthogonalAction.cmap_rot_comp, cmap_orient]

variable {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma orient_pullWithin (θ : Solder Y (Rn d)) (f : X → Y) (s : Set X) {x : X}
    (hf : (diffWithin f s x).IsInvertible) (hθ : (θ (f x)).IsInvertible) :
    (θ.pullWithin f s).orient x = θ.orient.pullWithin f s x := by
  rw [orient_eq_iff]
  change LinearOrientation.fmap ((θ (f x)).toLinearMap.comp (diffWithin f s x).toLinearMap)
    ((LinearOrientation.fmap (diffWithin f s x).toLinearMap).symm (θ.orient (f x))) = _
  rw [LinearOrientation.fmap_comp_apply, SignEquiv.apply_symm_apply]
  · exact θ.cmap_orient _
  · exact hθ.bijective
  · exact hf.bijective

end Solder
end Yamabe.Manifolds

end

end

end OAI
