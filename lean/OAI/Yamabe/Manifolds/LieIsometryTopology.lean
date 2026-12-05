module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace OAI

/-!
Real linear isometries `E ≃ₗᵢ F` carry operator metric; compact if finite dimensional.
Defines submodule `skew E` of their Lie algebra (Hilbert case).
-/

public noncomputable section

open scoped Topology InnerProductSpace
open Topology

namespace Yamabe.Manifolds

section Isom

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem injective_isom : Function.Injective (fun f : E ≃ₗᵢ[ℝ] F => (f : E →L[ℝ] F)) :=
  fun _ _ h => LinearIsometryEquiv.ext fun x => congrArg (fun l : E →L[ℝ] F => l x) h

instance : MetricSpace (E ≃ₗᵢ[ℝ] F) :=
  MetricSpace.induced _ injective_isom inferInstance

theorem isometry_isom : Isometry (fun f : E ≃ₗᵢ[ℝ] F => (f : E →L[ℝ] F)) := fun _ _ => rfl

theorem continuous_isom : Continuous (fun f : E ≃ₗᵢ[ℝ] F => (f : E →L[ℝ] F)) :=
  isometry_isom.continuous

private theorem d_le (f g : E ≃ₗᵢ[ℝ] F) : dist f.symm g.symm ≤ dist f g := by
  change dist (_ : F →L[ℝ] E) _ ≤ dist (_ : E →L[ℝ] F) _
  rw [dist_comm _ (g : E →L[ℝ] F), dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro y
  change ‖f.symm y - g.symm y‖ ≤ _
  rw [← f.norm_map, map_sub, f.apply_symm_apply]
  simpa using ((g : E →L[ℝ] F) - f).le_opNorm (g.symm y)

theorem isometry_isom_symm : Isometry (fun f : E ≃ₗᵢ[ℝ] F => f.symm) :=
  Isometry.of_dist_eq fun f g => le_antisymm (d_le f g) (d_le f.symm g.symm)

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    CompactSpace (E ≃ₗᵢ[ℝ] F) := by
  cases isEmpty_or_nonempty (E ≃ₗᵢ[ℝ] F)
  · infer_instance
  rename_i he
  constructor
  rw [isometry_isom.isEmbedding.isCompact_iff, Set.image_univ]
  have hr : Set.range (fun f : E ≃ₗᵢ[ℝ] F => (f : E →L[ℝ] F)) =
      ⋂ x : E, {l : E →L[ℝ] F | ‖l x‖ = ‖x‖} := by
    ext l
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred]
    constructor
    · rintro ⟨f,rfl⟩
      exact f.norm_map
    · intro h
      let f : E →ₗᵢ[ℝ] F := ⟨l, h⟩
      obtain ⟨e⟩ := he
      have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := f.toLinearMap) e.toLinearEquiv.finrank_eq).mp f.injective
      exact ⟨LinearIsometryEquiv.ofSurjective f sur, rfl⟩
  refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ ?_
  · rw [hr]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · rintro _ ⟨f,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)

end Isom

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def skew : Submodule ℝ (E →L[ℝ] E) :=
  skewAdjoint.submodule ℝ (E →L[ℝ] E)

theorem isClosed_skew : IsClosed (skew E : Set (E →L[ℝ] E)) :=
  isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_neg

instance : CompleteSpace (skew E) := (isClosed_skew E).completeSpace_coe

variable {E}

theorem mem_skew_iff {x : E →L[ℝ] E} : x ∈ skew E ↔ x.adjoint = -x := Iff.rfl

theorem mem_skew_iff_inner {x : E →L[ℝ] E} :
    x ∈ skew E ↔ ∀ u v, ⟪x u, v⟫_ℝ = -⟪u, x v⟫_ℝ := by
  rw [mem_skew_iff]
  constructor
  · intro h u v
    rw [← x.adjoint_inner_right, h, neg_apply, inner_neg_right]
  · intro h
    ext v
    apply ext_inner_left ℝ
    intro u
    rw [x.adjoint_inner_right, h, neg_apply, inner_neg_right]

variable (E)

def skewProj : (E →L[ℝ] E) →L[ℝ] skew E :=
  skewAdjointPartL ℝ (E →L[ℝ] E)

theorem skewProj_coe (x : skew E) : skewProj E (x : E →L[ℝ] E) = x :=
  LinearMap.congr_fun (skewAdjointPart_comp_subtype_skewAdjoint ℝ (A := E →L[ℝ] E)) x

end Yamabe.Manifolds

end

end OAI
