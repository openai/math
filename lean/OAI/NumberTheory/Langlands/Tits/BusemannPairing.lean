module

public import OAI.NumberTheory.Langlands.Tits.TitsCone
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Pairing at infinity

Busemann asymptotics, bounds, and realization of addition.
-/

public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
variable {t : ℝ}

lemma busemann_ray_le (ξ η : Tits X) (x : X) (ht : 0 ≤ t) :
    ξ.busemann x (η.ray x t) ≤ -t * pairing ξ η := by
  have h : Tendsto (fun s : ℝ ↦ t ^ 2 * dist η 0 ^ 2 / 2 / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := h.const_add (-t * pairing ξ η)
  rw [add_zero] at h'
  refine le_of_tendsto_of_tendsto (tendsto_Q ..) h' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hb := pow_le_pow_left₀ dist_nonneg (ray_pair_bound ξ η x hs.le ht) 2
  rw [dist_comm, dist_dilate_sq _ _ hs.le ht] at hb
  unfold Q
  field_simp
  linarith

lemma tendsto_pairing (ξ η : Tits X) (x : X) :
    Tendsto (fun t ↦ ξ.busemann x (η.ray x t) / t) atTop (𝓝 (-pairing ξ η)) := by
  have h := (((tendsto_ratio ξ η x x).pow 2).sub_const
    (dist ξ 0 ^ 2 + dist η 0 ^ 2)).div_const 2
  rw [show (dist ξ η ^ 2 - (dist ξ 0 ^ 2 + dist η 0 ^ 2)) / 2 =
    -pairing ξ η by unfold pairing; ring] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := ξ.dist_ray_sq_le x (η.ray x t) ht.le
    rw [dist_comm x, dist_ray_base _ _ ht.le] at h
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_le_iff₀' ht]
    linarith [ξ.busemann_ray_le η x ht.le]

lemma Tracks.busemann_limit {ξ : Tits X} {f : ℝ → X} (hf : ξ.Tracks f)
    (η : Tits X) (x : X) :
    Tendsto (fun t ↦ η.busemann x (f t) / t) atTop (𝓝 (-pairing η ξ)) := by
  have he := (hf x).mul_const (dist η 0)
  rw [zero_mul] at he
  have h : Tendsto (fun t ↦ η.busemann (f t) (ξ.ray x t) / t) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ he
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_busemann ..) ht.le
  have h' := (η.tendsto_pairing ξ x).sub h
  rw [sub_zero] at h'
  refine h'.congr fun t ↦ ?_
  rw [← busemann_add η x (f t) (ξ.ray x t), add_div, add_sub_cancel_right]

lemma dilate_busemann (ξ : Tits X) (x y : X) (ht : 0 ≤ t) :
    (dilate t ξ).busemann x y = t * ξ.busemann x y := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  refine tendsto_nhds_unique (tendsto_dist_sub ..) ?_
  have h : Tendsto (fun s : ℝ ↦ t * s) atTop atTop :=
    tendsto_id.const_mul_atTop ht
  refine (((ξ.tendsto_dist_sub x y).comp h).const_mul t).congr fun s ↦ ?_
  simp only [Function.comp_apply, dilate_ray _ _ _ ht.le, dist_dilate_zero _ ht.le]
  ring

/-- Following a second direction realizes addition at infinity. -/
lemma Tracks.ray_add {ξ : Tits X} {f : ℝ → X} (hf : ξ.Tracks f) (η : Tits X) :
    (coneAdd ξ η).Tracks (fun t ↦ η.ray (f t) t) := by
  intro x
  let ζ := coneAdd ξ η
  have hd : dist ξ ζ = dist η 0 := by
    simpa using dist_coneAdd_flow ξ η (le_refl 0) zero_le_one
  have hp : pairing η ζ = pairing η ξ + dist η 0 ^ 2 := by
    unfold ζ coneAdd
    rw [pairing_comm, pairing_dilate _ _ (by norm_num),
      pairing_interp_right _ _ (by norm_num) (by norm_num), pairing_self,
      pairing_comm η]
    ring
  have h := (((hf.tendsto (ζ.tracks_ray x)).pow 2).add
    (((η.tendsto_pairing ζ x).sub (hf.busemann_limit η x)).const_mul 2)).add_const
      (dist η 0 ^ 2)
  rw [hd, hp, show dist η 0 ^ 2 +
    2 * (-(pairing η ξ + dist η 0 ^ 2) - -pairing η ξ) + dist η 0 ^ 2 = 0 by ring] at h
  change Tendsto (fun t ↦ dist (η.ray (f t) t) (ζ.ray x t) / t) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds
    (show 0 < ε^2 by positivity))] with t ht he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt ?_ he
  rw [← sub_div, busemann_sub]
  field_simp
  linarith [η.dist_ray_sq_le (f t) (ζ.ray x t) ht.le]

end OAI.NumberTheory.Langlands.Tits
