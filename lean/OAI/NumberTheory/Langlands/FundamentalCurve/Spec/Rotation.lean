module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Finite orthogonal groups

Here "rotation" doesn't impose any orientation condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Topology

abbrev Rotation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  V ≃ₗᵢ[ℝ] V

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Rotation.clm (g : Rotation V) : V →L[ℝ] V :=
  g.toLinearIsometry.toContinuousLinearMap

@[simp] lemma Rotation.clm_apply (g : Rotation V) (x : V) : Rotation.clm g x = g x := rfl

lemma Rotation.clm_injective : Function.Injective (Rotation.clm (V := V)) :=
  fun _ _ h => LinearIsometryEquiv.ext fun x => DFunLike.congr_fun h x

scoped instance : MetricSpace (Rotation V) :=
  .induced _ Rotation.clm_injective inferInstance

scoped instance : MeasurableSpace (Rotation V) := borel _
scoped instance : BorelSpace (Rotation V) := ⟨rfl⟩

lemma Rotation.clm_isometry : Isometry (Rotation.clm (V := V)) := fun _ _ => rfl

@[fun_prop] lemma Rotation.continuous_clm : Continuous (Rotation.clm (V := V)) :=
  clm_isometry.continuous

scoped instance : ContinuousEval (Rotation V) V V where
  continuous_eval := (Rotation.continuous_clm.comp continuous_fst).clm_apply continuous_snd

scoped instance : IsTopologicalGroup (Rotation V) where
  continuous_mul := Rotation.clm_isometry.isEmbedding.continuous_iff.mpr <|
    (Rotation.continuous_clm.comp continuous_fst).mul (Rotation.continuous_clm.comp continuous_snd)
  continuous_inv := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [NNReal.coe_one, one_mul]
    change dist (Rotation.clm x⁻¹) (Rotation.clm y⁻¹) ≤ dist (Rotation.clm x) (Rotation.clm y)
    rw [dist_comm (Rotation.clm x), dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    convert (Rotation.clm y - Rotation.clm x).le_opNorm (y.symm v) using 1
    · rw [← LinearIsometryEquiv.norm_map x, sub_apply, map_sub]
      change ‖x (x.symm v) - x (y.symm v)‖ = ‖y (y.symm v) - x (y.symm v)‖
      simp
    · simp

variable [FiniteDimensional ℝ V]

lemma Rotation.range_clm :
    Set.range Rotation.clm = {f : V →L[ℝ] V | ∀ x, ‖f x‖ = ‖x‖} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩ x
    exact g.norm_map _
  · intro h
    let e : V →ₗᵢ[ℝ] V := ⟨f.toLinearMap, h⟩
    have hs : Function.Surjective f.toLinearMap :=
      LinearMap.injective_iff_surjective.mp e.injective
    exact ⟨LinearIsometryEquiv.ofSurjective e hs, by ext; rfl⟩

lemma Rotation.clm_isClosedEmbedding : IsClosedEmbedding (Rotation.clm (V := V)) := by
  refine ⟨clm_isometry.isEmbedding, ?_⟩
  rw [range_clm, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const

scoped instance : CompactSpace (Rotation V) := by
  constructor
  rw [Rotation.clm_isometry.isEmbedding.isInducing.isCompact_iff, Set.image_univ]
  apply (isCompact_closedBall 0 1).of_isClosed_subset Rotation.clm_isClosedEmbedding.isClosed_range
  rintro _ ⟨g, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by simp)

lemma Rotation.measurable_iff {X : Type*} [MeasurableSpace X] {f : X → Rotation V} :
    Measurable f ↔ Measurable (fun x ↦ Rotation.clm (f x)) :=
  clm_isClosedEmbedding.measurableEmbedding.measurable_comp_iff.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
