module

public import OAI.NumberTheory.Langlands.Tits.TPair
public import OAI.NumberTheory.Langlands.CAT0TangentCone
public import OAI.NumberTheory.Langlands.ConeDefs
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.CAT0FirstVariation
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits.TitsCone
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# First variation and directions at infinity

In particular, Busemann derivative and the tangent pairing `tpair`.
-/

public section
noncomputable section

open Filter Topology Set
namespace OAI.NumberTheory.Langlands.Tits

open Langlands

variable {X : Type*} [MetricSpace X]

/-- Initial velocity of the ray. -/
@[expose] def tangent (ξ : Tits X) (p : X) := geoLog p (ξ.ray p 1)

@[simp] lemma zero_tangent (p : X) : (0 : Tits X).tangent p = 0 := rfl

variable [CAT0 X] {t : ℝ}

lemma tangent_speed (ξ : Tits X) (p : X) : dist (ξ.tangent p) 0 = dist ξ 0 := by
  rw [tangent, dist_geoLog_zero, dist_comm, dist_ray_base _ _ zero_le_one, one_mul]

lemma tangent_dist (ξ η : Tits X) (p : X) :
    dist (ξ.tangent p) (η.tangent p) ≤ dist ξ η :=
  (dist_geoLog_le ..).trans (by simpa using dist_ray_le ξ η p zero_le_one)

lemma interp_one_ray (ξ : Tits X) (p : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp p (ξ.ray p 1) t = ξ.ray p t := by
  simpa using ξ.interp_ray_div p ht ht'

lemma geoLog_ray (ξ : Tits X) (p : X) (ht : 0 ≤ t) :
    geoLog p (ξ.ray p t) = dilate t (ξ.tangent p) := by
  rcases le_total t 1 with h|h
  · rw [← interp_one_ray _ _ ht h, geoLog_interp _ _ ht h]; rfl
  · have h' := zero_lt_one.trans_le h
    rw [tangent, ← interp_ray_div _ _ zero_le_one h, one_div,
      geoLog_interp _ _ (inv_nonneg.mpr ht) (inv_le_one_of_one_le₀ h),
      dilate_dilate _ ht (inv_nonneg.mpr ht), mul_inv_cancel₀ h'.ne', one_dilate]

lemma tangent_contraction [CompleteSpace X] (p : X) :
    ConeContraction (fun ξ : Tits X ↦ ξ.tangent p) where
  dist_le ξ η := tangent_dist ξ η p
  map_dilate a ξ := by
    rw [← dilate_clamp, ← dilate_clamp a (tangent _ _),
      tangent, dilate_ray _ _ _ (le_max_right ..), mul_one,
      geoLog_ray _ _ (le_max_right ..)]

lemma tendsto_tangent_dist (ξ η : Tits X) (p : X) :
    Tendsto (fun t ↦ dist (ξ.ray p t) (η.ray p t) / t)
      (𝓝[>] 0) (𝓝 (dist (ξ.tangent p) (η.tangent p))) := by
  refine (tendsto_dist_geoLog ..).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [interp_one_ray _ _ ht.1.le ht.2, interp_one_ray _ _ ht.1.le ht.2]

lemma busemann_hinge (ξ : Tits X) (p x : X) :
    -pairing (ξ.tangent p) (geoLog p x) ≤ ξ.busemann p x := by
  have h := geoLog_hinge p (ξ.ray p 1) x
  rw [dist_comm p (ξ.ray ..), dist_ray_base _ _ zero_le_one] at h
  unfold tangent
  linear_combination (h + dist_ray_sq_le ξ p x zero_le_one)/2

lemma variation (ξ : Tits X) (p x : X) :
    Tendsto (fun t ↦ ξ.busemann p (interp p x t) / t)
      (𝓝[>] 0) (𝓝 (-pairing (ξ.tangent p) (geoLog p x))) := by
  have h := first_variation p x (ξ.ray p 1)
  rw [pairing_comm] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [le_div_iff₀ ht.1, neg_mul, mul_comm _ t, ← pairing_dilate_right _ _ ht.1.le,
      ← geoLog_interp _ _ ht.1.le ht.2]
    exact busemann_hinge ..
  · filter_upwards [CATangent.eventually_pos] with t ht
    rw [dist_comm p (ξ.ray ..), dist_ray_base _ _ zero_le_one, ← div_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    simpa [Q] using ξ.busemann_le_Q p (interp p x t) zero_lt_one

lemma variation_ray (ξ η : Tits X) (p : X) :
    Tendsto (fun t ↦ ξ.busemann p (η.ray p t) / t)
      (𝓝[>] 0) (𝓝 (-pairing (ξ.tangent p) (η.tangent p))) := by
  refine (variation ..).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [interp_one_ray _ _ ht.1.le ht.2]

lemma tpair_eq (ξ η : Tits X) (p : X) :
    ξ.tpair η p = pairing (ξ.tangent p) (η.tangent p) := by
  rw [tpair, (variation_ray ..).limUnder_eq, neg_neg]

lemma tendsto_tpair (ξ η : Tits X) (p : X) :
    Tendsto (fun t ↦ -ξ.busemann p (η.ray p t) / t)
      (𝓝[>] 0) (𝓝 (ξ.tpair η p)) := by
  simpa only [tpair_eq, neg_neg, neg_div] using (variation_ray ξ η p).neg

lemma tpair_comm (ξ η : Tits X) (p : X) : ξ.tpair η p = η.tpair ξ p := by
  rw [tpair_eq, tpair_eq, pairing_comm]

lemma tangent_dist_sq (ξ η : Tits X) (p : X) :
    dist (ξ.tangent p) (η.tangent p) ^ 2 =
      dist ξ 0 ^ 2 + dist η 0 ^ 2 - 2 * ξ.tpair η p := by
  rw [tpair_eq, dist_sq_eq, tangent_speed, tangent_speed]

lemma tendsto_tpair_dist (ξ η : Tits X) (p : X) :
    Tendsto (fun t ↦ dist (ξ.ray p t) (η.ray p t) / t) (𝓝[>] 0)
      (𝓝 (√(dist ξ 0 ^ 2 + dist η 0 ^ 2 - 2 * ξ.tpair η p))) := by
  rw [← tangent_dist_sq, Real.sqrt_sq dist_nonneg]
  exact tendsto_tangent_dist ..

lemma pairing_le_tpair (ξ η : Tits X) (p : X) : pairing ξ η ≤ ξ.tpair η p := by
  have h := pow_le_pow_left₀ dist_nonneg (tangent_dist ξ η p) 2
  rw [tangent_dist_sq, dist_sq_eq ξ η] at h
  linear_combination h / 2

lemma tpair_hinge (ξ η : Tits X) (p : X) (ht : 0 ≤ t) :
    -t * ξ.tpair η p ≤ ξ.busemann p (η.ray p t) := by
  rw [tpair_eq, neg_mul, ← pairing_dilate_right _ _ ht, ← geoLog_ray _ _ ht]
  exact busemann_hinge ..

/-- Lower semicontinuity, in terms of eventual lower bounds. -/
lemma eventually_lt_tpair {ι : Type*} {l : Filter ι}
    {ξ η : Tits X} {p : X} {u v : ι → Tits X} {w : ι → X}
    (hu : Tendsto u l (𝓝 ξ)) (hv : Tendsto v l (𝓝 η)) (hw : Tendsto w l (𝓝 p))
    {a : ℝ} (ha : a < ξ.tpair η p) :
    ∀ᶠ i in l, a < (u i).tpair (v i) (w i) := by
  obtain ⟨t, ht, hat⟩ := (CATangent.eventually_pos.and
    ((tendsto_tpair ξ η p).eventually (lt_mem_nhds ha))).exists
  filter_upwards [((hu.busemann hw
    (hv.tits_ray hw tendsto_const_nhds)).neg.div_const t).eventually (lt_mem_nhds hat)] with i hi
  refine hi.trans_le ((div_le_iff₀ ht).mpr ?_)
  linear_combination tpair_hinge (u i) (v i) (w i) ht.le

end OAI.NumberTheory.Langlands.Tits
