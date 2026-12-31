module

public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.Tits.BusemannPairing

/-! # Solar charge rules -/

namespace OAI.NumberTheory.Langlands.LMS

open _root_.Filter Topology

variable {C : Ac} [Tensor C] [Rows C] {G L : LMS C} {A B : Row C}

namespace Solar

open Geometry.Langlands

variable [G.Cone] (R : G.Solar L)

theorem ray (x : G A) (t : ℝ) : (R.dir x).ray 0 t = R (dilate t x) := by
  rcases le_total t 0 with h | h
  · rw [Tits.ray_nonpos _ _ h, ← dilate_clamp, max_eq_right h, zero_dilate, R.map_zero]
  have hr : IsGeoRay (fun s => R (dilate s x)) := by
    intro s t hs ht
    beta_reduce
    rw [zero_dilate, R.map_zero, R.dist_zero, one_dilate]
    refine le_antisymm ((R.dist_le ..).trans (dist_dilate_dilate x hs ht).le) ?_
    refine le_trans (le_of_eq ?_) (abs_dist_sub_le _ _ 0)
    rw [R.dist_zero, R.dist_zero, dist_dilate_zero _ hs, dist_dilate_zero _ ht,
      ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  have hex : ∃ ξ : Tits (L A), ∀ t, 0 ≤ t → ξ.ray 0 t = R (dilate t x) :=
    ⟨titsEnd _, fun t ht => by simpa only [zero_dilate, R.map_zero] using hr.titsEnd_ray ht⟩
  exact Classical.epsilon_spec hex t h

theorem norm (x : G A) : dist (R.dir x) 0 = dist x 0 := by
  simpa only [R.ray, one_mul, one_dilate, R.dist_zero] using
    ((R.dir x).dist_ray_base 0 zero_le_one).symm

theorem dil (x : G A) {r : ℝ} (hr : 0 ≤ r) : R.dir (dilate r x) = dilate r (R.dir x) := by
  apply Tits.unique 0
  intro t ht
  rw [Tits.dilate_ray _ _ _ hr, R.ray, R.ray, dilate_dilate _ ht hr, mul_comm]

theorem dc (A : Row C) : ConeContraction (R.dir (A := A)) where
  dist_le x y := by
    apply le_of_tendsto ((R.dir x).tendsto_ratio (R.dir y) 0 0)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [R.ray, R.ray, div_le_iff₀' ht, ← dist_dilate _ _ ht.le]
    exact R.dist_le ..
  map_dilate r x := by simpa only [dilate_clamp] using R.dil x (le_max_right r 0)

theorem tendsto (x : G A) (z : L A) :
    Tendsto (fun t : ℝ => (t ^ 2 * dist x 0 ^ 2 - dist (R (dilate t x)) z ^ 2) / (2 * t))
      atTop (𝓝 (-(R.dir x).busemann 0 z)) := by
  refine ((R.dir x).tendsto_Q 0 z).neg.congr' (Eventually.of_forall fun t => ?_)
  simp only [Tits.Q, R.ray, R.norm]
  rw [← neg_div, neg_sub, dist_comm z]

theorem j (x : G A) (z : L A) : R.J x z = -(R.dir x).busemann 0 z :=
  (R.tendsto x z).limUnder_eq

theorem slope (x : G A) (z : L A) :
    Tendsto (fun t : ℝ => pairing (R (dilate t x)) z / t) atTop (𝓝 (R.J x z)) := by
  have h := (R.tendsto x z).add (tendsto_const_nhds.div_atTop
    (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) (a := dist z 0 ^ 2 / 2))
  rw [add_zero, ← R.j] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pairing, R.dist_zero, dist_dilate_zero _ ht.le]
  ring

theorem of_cone [L.Cone] (x : G A) (z : L A) : R.J x z = pairing (R x) z := by
  refine tendsto_nhds_unique (R.slope _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have he : IsRadialPoint (R x) t (R (dilate t x)) := by
    have h := (R.dir x).dist_ray 0 ht.le zero_le_one
    rw [R.ray, R.ray, R.norm, one_dilate] at h
    rw [IsRadialPoint, R.dist_zero, R.dist_zero]
    exact ⟨dist_dilate_zero _ ht.le, h⟩
  rw [he.eq ht.le, pairing_dilate _ _ ht.le, mul_div_cancel_left₀ _ ht.ne']

theorem pairing_src (x y : G A) : pairing x y ≤ R.J x (R y) := by
  apply ge_of_tendsto (R.slope _ _)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀' ht, ← pairing_dilate _ _ ht.le, pairing, pairing,
    R.dist_zero, R.dist_zero]
  gcongr
  exact R.dist_le ..

theorem cross_ray [G.Pure] (x : G A) (u : L B) {t : ℝ} (ht : 0 ≤ t) :
    L.cross (R (dilate t x)) u = t * rk x * rk u := by
  have hr := rk_dilate x ht
  simp only [G.rk_zero, sub_zero] at hr
  rw [L.cross_eq_of_centered_shift, R.rk_map, hr]
  rw [R.rk_map, ← R.map_shift, R.centered_iff]
  exact G.centered_shift _

theorem mul [G.Pure] (x : G A) (y : G B) (z : L A) (u : L B) :
    R.J (G.mul x y) (L.mul z u) = R.J x z + R.J y u + (rk x * rk u + rk y * rk z) := by
  refine tendsto_nhds_unique (R.slope _ _)
    ((((R.slope x z).add (R.slope y u)).add tendsto_const_nhds).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← G.mul_dilate, R.map_mul, L.pairing_mul, R.cross_ray _ _ ht.le,
    L.cross_comm z, R.cross_ray _ _ ht.le]
  field_simp
  ring

theorem sum (h : A.Same B) (x : G A) (y : G B) (z : L A) (u : L B) :
    h.sum.dim * R.J (G.sum h x y) (L.sum h z u) = A.dim * R.J x z + B.dim * R.J y u := by
  refine tendsto_nhds_unique ((R.slope _ _).const_mul _)
    ((((R.slope x z).const_mul _).add ((R.slope y u).const_mul _)).congr' ?_)
  filter_upwards with t
  rw [← G.sum_dilate, R.map_sum, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div]
  congr 1
  let x' := R (dilate t x)
  let y' := R (dilate t y)
  have hz := L.dist_sum_sq h z 0 u 0
  have hx := L.dist_sum_sq h x' 0 y' 0
  rw [L.sum_zero_zero] at hz hx
  unfold pairing
  linear_combination - hx/2 - hz/2 + L.dist_sum_sq h x' z y' u/2

theorem all : R.Laws where
  dir_ray := R.ray
  dir_norm := R.norm
  dir_cone := R.dc
  J_eq := R.j
  J_of_cone := R.of_cone
  rank := R.rk_map
  J_seq x z := by rw [R.j]; exact R.tendsto ..
  J_quad x y z u := by
    simp only [R.j]
    rw [mul_comm, dist_comm z]
    calc
      _ = _ := by ring
      _ ≤ _ := (R.dir x).busemann_quadrilateral (R.dir y) 0 0 u z
      _ ≤ _ := mul_le_mul_of_nonneg_left ((R.dc _).dist_le x y) dist_nonneg
  pairing_le := R.pairing_src
  J_self x := by
    have h := (R.dir x).busemann_ray 0 zero_le_one
    rw [R.ray, one_dilate, R.norm] at h
    rw [R.j, h]; ring
  J_dilate x z _ h := by
    rw [R.j, R.j, R.dil x h, Tits.dilate_busemann _ _ _ h, mul_neg]
  J_zero_left {A} z := by
    have h := R.norm (0 : G A)
    rw [dist_self, dist_eq_zero] at h
    rw [R.j, h, Tits.zero_busemann, neg_zero]
  J_zero_right x := by rw [R.j, Tits.busemann_self, neg_zero]
  J_shift_left x z t := by
    refine tendsto_nhds_unique (R.slope ..)
      (((R.slope x z).add tendsto_const_nhds).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [dilate_shift _ hr.le, R.map_shift, pairing_shift, L.rk_zero]
    field_simp
    ring
  J_shift_right x z t := by
    refine tendsto_nhds_unique (R.slope ..)
      (((R.slope x z).add tendsto_const_nhds).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h := rk_dilate x hr.le
    rw [G.rk_zero, sub_zero, sub_zero] at h
    rw [pairing_shift_right, R.rk_map, h, L.rk_zero]
    field_simp
    ring
  J_act e x z := by
    refine tendsto_nhds_unique (R.slope ..) ((R.slope x z).congr' ?_)
    filter_upwards with t
    rw [← G.act_dilate, R.map_act, pairing, pairing, ← L.act_zero e, L.dist_act,
      L.dist_act, L.dist_act]
  J_sum := R.sum
  J_mul := R.mul

end Solar

public theorem jTheory : JTheory where
  laws R := R.all

end OAI.NumberTheory.Langlands.LMS
