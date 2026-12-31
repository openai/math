module

public import OAI.NumberTheory.Langlands.LMS.Solar.Flow
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0Ray

/-! # Solar flow laws -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Solar

open Geometry.Langlands

open _root_.Filter Topology

theorem bend {X : Type*} [MetricSpace X] [CAT0 X]
    (ξ : Tits X) (z o : X) (t : ℝ) :
    Tendsto (fun s => interp z (ξ.ray o s) (max t 0 / s)) atTop (𝓝 (ξ.ray z t)) := by
  have e : ξ.ray z (max t 0) = ξ.ray z t := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h, ξ.ray_nonpos _ le_rfl, ξ.ray_nonpos _ h]
    · rw [max_eq_left h]
  rw [← e, tendsto_iff_dist_tendsto_zero]
  set r := max t 0
  have hr := le_max_right t 0
  have hm : Tendsto (fun s => r / s * dist o z) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := r)).div_atTop tendsto_id
    simpa using this.mul_const (dist o z)
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ hm
  filter_upwards [eventually_gt_atTop r] with s hs
  have p := hr.trans_lt hs
  have q := div_nonneg hr p.le
  have h := dist_interp_interp_le z (ξ.ray o s) z (ξ.ray z s)
    q ((div_le_one p).mpr hs.le)
  rw [ξ.interp_ray_div _ hr hs.le, dist_self, mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ξ.ray_dist_le ..) q)

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {G L : LMS C}
  [JTheory.{u}] [G.Cone] (R : G.Solar L)

theorem arr {A} (x : G A) (z : L A) (t : ℝ) :
    Tendsto (fun s => interp z (R (dilate s x)) (max t 0 / s))
      atTop (𝓝 (R.flow x z t)) := by
  simpa only [R.laws.dir_ray, flow] using bend (R.dir x) z 0 t

theorem flowLaws : R.FlowLaws where
  act e x z t := by
    refine tendsto_nhds_unique (R.arr ..)
      ((((L.continuous_act e).tendsto _).comp (R.arr x z t)).congr (fun s => ?_))
    rw [Function.comp_apply, L.act_interp, ← R.map_act, G.act_dilate]
  sum h x y z w t := by
    refine tendsto_nhds_unique (R.arr ..)
      ((((L.continuous_sum h).tendsto _).comp ((R.arr x z t).prodMk_nhds (R.arr y w t))).congr
        (fun s => ?_))
    simp only [Function.comp_apply]
    rw [L.sum_interp, ← R.map_sum, G.sum_dilate]
  mul x y z w t := by
    refine tendsto_nhds_unique (R.arr ..)
      ((((L.continuous_mul _ _).tendsto _).comp ((R.arr x z t).prodMk_nhds (R.arr y w t))).congr
        (fun s => ?_))
    simp only [Function.comp_apply]
    rw [L.mul_interp, ← R.map_mul, G.mul_dilate]
  scalar {A} z c t ht := by
    have hz : R (0 : G A) = 0 := dist_eq_zero.mp (by rw [R.dist_zero, dist_self])
    have hg : IsGeoRay (fun s => shift z (s*c)) := by
      apply IsGeoRay.of_dist |c|
      intro s t _ _
      rw [BTMetric.dist_shift_shift_self, ← sub_mul, L.mass, Real.sqrt_one, one_mul, abs_mul]
    have hm : ∀ᶠ s in atTop,
        dist (shift z (s*c)) ((R.dir (shift 0 c)).ray 0 s) ≤ dist z 0 := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [R.laws.dir_ray, dilate_shift _ hs, dilate_zero, R.map_shift,
        hz, BTMetric.dist_shift_shift]
    simpa only [zero_mul, shift_zero, flow] using (hg.asymptotic_bounded _ _ _ hm ht).symm

end OAI.NumberTheory.Langlands.LMS.Solar
