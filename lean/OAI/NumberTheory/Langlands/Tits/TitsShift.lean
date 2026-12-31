module

public import OAI.NumberTheory.Langlands.Tits.BusemannPairing
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Taking a cross-section at infinity

Compare motions of bounded length based far along a ray D. Their limiting separation
is bounded by the separation in the Tits cone, even *after* translating both vectors
there along D. This implies tangency statements.
-/

public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  {L s : ℝ}

lemma tendsto_busemann_shift (ξ D : Tits X) (x : X) (hs : 0 ≤ s) :
    Tendsto (fun t ↦ ξ.busemann (D.ray x (t-s)) (D.ray x t)) atTop
      (𝓝 (-s * pairing ξ D)) := by
  have h := (ξ.tendsto_pairing D x).const_mul s
  rw [mul_neg, ← neg_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop s] with t ht
    have ht0 := hs.trans_lt ht
    have h0 := sub_nonneg.mpr ht.le
    have h1 := sub_le_self t hs
    have hb := ξ.busemann_interp_le x x (D.ray x t) (div_nonneg h0 ht0.le)
      ((div_le_one ht0).mpr h1)
    rw [interp_ray_div _ _ h0 h1, busemann_self, mul_zero, zero_add,
      sub_div, div_self ht0.ne'] at hb
    rw [← ξ.busemann_sub x (D.ray x (t-s)), ← mul_div_assoc, ← div_mul_eq_mul_div]
    linarith
  · filter_upwards [eventually_ge_atTop s] with t ht
    have hb := ξ.busemann_ray_le D (D.ray x (t-s)) hs
    rwa [D.ray_ray _ (sub_nonneg.mpr ht) hs, sub_add_cancel] at hb

lemma ray_shift_sq (ξ D : Tits X) (x : X) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    dist (ξ.ray (D.ray x (s*L)) L) ((coneAdd ξ (dilate s D)).ray x L) ^ 2 ≤
      2 * L * (-(s*L) * pairing ξ D - ξ.busemann x (D.ray x (s*L))) := by
  let ζ := coneAdd ξ (dilate s D)
  have h := ξ.dist_ray_sq_le (D.ray x (s*L)) (ζ.ray x L) hL
  rw [← ξ.busemann_sub x] at h
  have he := dist_ray_le ζ (dilate s D) x hL
  rw [dilate_ray _ _ _ hs, dist_comm,
    show dist ζ (dilate s D) = _ from dist_coneAdd_right ..] at he
  have hp : pairing ξ ζ = dist ξ 0 ^ 2 + s * pairing ξ D := by
    dsimp [ζ]
    rw [coneAdd, pairing_comm, pairing_dilate _ _ (by norm_num),
      pairing_interp_left _ _ (by norm_num) (by norm_num), pairing_dilate_right _ _ hs,
      pairing_self]
    ring
  have hb := ξ.busemann_ray_le ζ x hL
  rw [hp] at hb
  change dist _ (ζ.ray x L) ^ 2 ≤ _
  linarith [pow_le_pow_left₀ dist_nonneg he 2, mul_le_mul_of_nonneg_left hb hL]

lemma tendsto_ray_shift (ξ D : Tits X) (x : X) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    Tendsto (fun t ↦ dist (ξ.ray (D.ray x t) L)
      ((coneAdd ξ (dilate s D)).ray (D.ray x (t-s*L)) L)) atTop (𝓝 0) := by
  have h := ((ξ.tendsto_busemann_shift D x (mul_nonneg hs hL)).const_sub
    (-(s*L) * pairing ξ D)).const_mul (2 * L)
  rw [sub_self, mul_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (s*L), h.eventually (gt_mem_nhds
    (show 0 < ε^2 by positivity))] with t ht he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hb := ξ.ray_shift_sq D (D.ray x (t-s*L)) hL hs
  rw [D.ray_ray _ (sub_nonneg.mpr ht) (mul_nonneg hs hL), sub_add_cancel] at hb
  exact hb.trans_lt he

lemma tangency_bound (ξ η D : Tits X) (x : X) (hL : 0 ≤ L) (hs : 0 ≤ s)
    {a : ℝ} (ha : L * dist (coneAdd ξ (dilate s D)) (coneAdd η (dilate s D)) < a) :
    ∀ᶠ t in atTop, dist (ξ.ray (D.ray x t) L) (η.ray (D.ray x t) L) < a := by
  have h := (ξ.tendsto_ray_shift D x hL hs).add (η.tendsto_ray_shift D x hL hs)
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr ha))] with t ht
  refine (dist_triangle4 _ ((coneAdd ξ (dilate s D)).ray (D.ray x (t-s*L)) L)
    ((coneAdd η (dilate s D)).ray (D.ray x (t-s*L)) L) _).trans_lt ?_
  rw [dist_comm _ (η.ray (D.ray x t) L)]
  linarith [dist_ray_le (coneAdd ξ (dilate s D)) (coneAdd η (dilate s D))
    (D.ray x (t-s*L)) hL]

lemma tangency (ξ η D : Tits X) (x : X) (hL : 0 ≤ L)
    (h : Tendsto (fun s ↦ dist (coneAdd ξ (dilate s D)) (coneAdd η (dilate s D)))
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ dist (ξ.ray (D.ray x t) L) (η.ray (D.ray x t) L)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h' := h.const_mul L
  rw [mul_zero] at h'
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (h'.eventually (gt_mem_nhds hε))).exists
  filter_upwards [tangency_bound ξ η D x hL hs hs'] with t ht
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]

lemma tangency_map {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : Y → Tits X}
    (hf : ConeContraction f) {p q d : Y} (hd : dist (f d) 0 = dist d 0)
    (hp : pairing (f p) (f d) = pairing p d) (hq : pairing (f q) (f d) = pairing q d)
    (x : X) (hL : 0 ≤ L)
    (h : Tendsto (fun s ↦ dist (coneAdd p (dilate s d)) (coneAdd q (dilate s d)))
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ dist ((f p).ray ((f d).ray x t) L) ((f q).ray ((f d).ray x t) L))
      atTop (𝓝 0) := by
  refine tangency _ _ _ x hL (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h)
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hd' : dist (f (dilate s d)) 0 = dist (dilate s d) 0 := by
    rw [hf.map_dilate, dist_dilate_zero _ hs, dist_dilate_zero _ hs, hd]
  have he {p : Y} (hp : pairing (f p) (f d) = pairing p d) :
      pairing (f p) (f (dilate s d)) = pairing p (dilate s d) := by
    rw [hf.map_dilate, pairing_dilate_right _ _ hs, pairing_dilate_right _ _ hs, hp]
  rw [← hf.map_dilate, ← hf.map_coneAdd hd' (he hp), ← hf.map_coneAdd hd' (he hq)]
  exact hf.dist_le ..

end OAI.NumberTheory.Langlands.Tits
