module

public import OAI.NumberTheory.Langlands.LMS.Tits
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.GradingRules
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Reweighting a disintegrated cone

When both the aggregate and the samples are cones, we want a cone for
the reweighted aggregate. Apply Tits disintegration with the identity
Tits systems at the samples.

-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open MeasureTheory _root_.Filter

noncomputable section

section

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Zero X] [CAT0Cone X]

private lemma ray_eval (x : X) (t : ℝ) :
    (titsEnd (fun s => dilate s x)).ray 0 t = dilate t x := by
  rcases le_total t 0 with ht | ht
  · rw [Tits.ray_nonpos _ _ ht, ← dilate_clamp, max_eq_right ht, zero_dilate]
  have h : IsGeoRay (fun s => dilate s x) := by
    intro a b ha hb
    simpa only [one_dilate, zero_dilate] using dist_dilate_dilate x ha hb
  simpa only [zero_dilate] using h.titsEnd_ray ht

private def coneIso : X ≃ᵢ Tits X where
  toFun x := titsEnd (fun s => dilate s x)
  invFun ξ := ξ.ray 0 1
  left_inv x := by simp only [ray_eval, one_dilate]
  right_inv ξ := by
    refine Tits.unique 0 (fun t ht => ?_)
    rw [ray_eval]
    refine Eq.symm (IsRadialPoint.eq ?_ ht)
    constructor
    · rw [ξ.dist_ray_base 0 ht, ξ.dist_ray_base 0 zero_le_one, one_mul]
    · simpa using ξ.isGeoRay 0 ht zero_le_one
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    refine tendsto_nhds_unique (Tits.tendsto_ratio _ _ 0 0)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ray_eval, ray_eval, dist_dilate x y ht.le, mul_div_cancel_left₀ _ ht.ne']

private lemma iso_eval (x : X) (t : ℝ) :
    (coneIso x).ray 0 t = dilate t x := ray_eval x t

end

private def coneTits {C : Ac} [Tensor C] [Rows C] (S : LMS C) [S.Cone] :
    S.TitsSystem where
  space := S
  solar := {
    toFun := id
    dist_le := fun _ _ => le_rfl
    dist_zero := fun _ => rfl
    map_act := fun _ _ => rfl
    map_shift := fun _ _ => rfl
    map_sum := fun _ _ _ => rfl
    map_mul := fun _ _ => rfl
  }
  iso := coneIso
  iso_zero _ := Tits.unique 0 (fun t _ => by simp [iso_eval])
  eval x t := (iso_eval x t).symm
  sup x y := by
    simpa only [iso_eval, dilate_sup, dist_self, zero_div] using tendsto_const_nhds
  inf x y := by
    simpa only [iso_eval, dilate_inf, dist_self, zero_div] using tendsto_const_nhds
  -- Naturality of grading under dilation, as in Dilational
  proj h z := by
    have h' (t : ℝ) : S.proj h (dilate t z) = dilate t (S.proj h z) :=
      S.proj_naturality S h h _ _ (dilate t) (fun _ _ => dilate_sup ..)
        (fun _ _ => (S.sum_dilate ..).symm) z
    simpa only [iso_eval, h', dist_self, zero_div] using tendsto_const_nhds
  rest h z := by
    have h' (t : ℝ) : S.rest h (dilate t z) = dilate t (S.rest h z) :=
      S.rest_naturality S h h _ (dilate t) _ (fun _ _ => dilate_inf ..)
        (fun _ _ => (S.sum_dilate ..).symm) z
    simpa only [iso_eval, h', dist_self, zero_div] using tendsto_const_nhds
  pure := id

open scoped NNReal
universe u v

/-- Reaggregate over a dominated probability. The new aggregate may again
be taken conical if the original system and the samples are conical. -/
theorem Disintegration.exists_weight_map_cone
    {C : Ac.{max u v}} [Tensor C] [Rows C] [HaveAggregation.{u,v}]
    [TitsTheory.{max u v}] [HaveTitsDisintegration.{max u v,v}]
    {Ω : Type v} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : LMS C} {L : Ω → LMS C}
    [S.Cone] [∀ i, (L i).Cone]
    (d : Disintegration S μ L) {c : ℝ≥0} (h : ν ≤ c • μ) :
    ∃ (T : LMS C) (d' : Disintegration T ν L), T.Cone ∧ Nonempty (d.WeightMap d') := by
  obtain ⟨U, d', ⟨w⟩⟩ := d.exists_weight_map h
  obtain ⟨T⟩ := TitsTheory.exists_tits U
  obtain ⟨D⟩ := exists_tits_disintegration d' T (fun i => coneTits (L i))
  refine ⟨T.space, D.toDisintegration, T.cone, ⟨fun x => D.lift (d.rep x), w.ac, ?_⟩⟩
  intro A x
  apply Represents.rel_lift
  refine (D.represents_iff (d.rep x)).mpr (fun t => ?_)
  exact (w.map_rel ((d.rel_rep x).dilate t)).represents

end

end OAI.NumberTheory.Langlands.LMS
