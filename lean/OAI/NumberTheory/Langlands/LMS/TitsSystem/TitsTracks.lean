module

public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.Geometry.Langlands.BTDilations

/-!
# Tracking at infinity

For an abstract Tits system, sublinear tracking commutes with operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.TitsSystem
open _root_.Filter Topology

section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f g h : ℝ → X}

private def near (f g : ℝ → X) : Prop :=
  Tendsto (fun t => dist (f t) (g t) / t) atTop (𝓝 0)

private theorem near.of_eq (h : f =ᶠ[atTop] g) : near f g :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with _ h; rw [h, dist_self, zero_div])

private theorem near.symm (hf : near f g) : near g f :=
  hf.congr fun t => by rw [dist_comm]

private theorem near.trans (hf : near f g) (hg : near g h) : near f h := by
  have H := hf.add hg
  rw [add_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) ht.le

private theorem near.prod (hf : near f g) {a b : ℝ → Y} (ha : near a b) :
    near (fun t => (f t, a t)) (fun t => (g t, b t)) := by
  have H := hf.max ha
  rw [max_self] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [Prod.dist_eq, max_div_div_right ht.le]

private theorem near.map (hf : near f g) {φ : X → Y} {K} (hφ : LipschitzWith K φ) :
    near (fun t => φ (f t)) (fun t => φ (g t)) := by
  have H := hf.const_mul (K : ℝ)
  rw [mul_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hφ.dist_le_mul ..) ht.le

end

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} (T : S.TitsSystem) {A B : Row C}

/-- Tracking by a point at infinity. -/
def Follows (f : ℝ → S A) (x : T.space A) : Prop := (T.iso x).Tracks f

theorem follows_of (f : ℝ → S A) (x : T.space A) (z : S A)
    (h : Tendsto (fun t => dist (f t) ((T.iso x).ray z t) / t) atTop (𝓝 0)) :
    T.Follows f x :=
  (T.iso x).tracks z h

theorem follows_ray (x : T.space A) (z : S A) : T.Follows ((T.iso x).ray z) x :=
  (T.iso x).tracks_ray z

theorem follows_zero (A) : T.Follows (fun _ => 0) (0 : T.space A) :=
  T.follows_of _ _ 0 (by simp [T.iso_zero])

variable {T}
namespace Follows

open Geometry.Langlands

private theorem near_zero {f : ℝ → S A} {x : T.space A} (hf : T.Follows f x) :
    near f ((T.iso x).ray 0) := hf 0

variable {f g : ℝ → S A} {x y : T.space A}
  {k : ℝ → S B} {z : T.space B}

theorem tendsto (hf : T.Follows f x) (hg : T.Follows g y) :
    Tendsto (fun t => dist (f t) (g t) / t) atTop (𝓝 (dist x y)) := by
  simpa only [T.iso.dist_eq] using Tits.Tracks.tendsto hf hg

theorem unique (hf : T.Follows f x) (hg : T.Follows f y) : x = y :=
  T.iso.injective (Tits.Tracks.unique hf hg)

theorem act (hf : T.Follows f x) (e : A.Iso B) :
    T.Follows (fun t => S.act e (f t)) (T.space.act e x) := by
  refine T.follows_of _ _ 0
    ((hf.near_zero.map (S.isometry_act e).lipschitzWith).trans (near.of_eq ?_))
  exact .of_forall fun t => by simp only [← T.eval, ← T.space.act_dilate, T.solar.map_act]

theorem shift (hf : T.Follows f x) (r : ℝ) :
    T.Follows (fun t => BT.shift (f t) (t*r)) (BT.shift x r) := by
  have h : near (fun t : ℝ => t * r) _ := near.of_eq .rfl
  refine T.follows_of _ _ 0
    (((hf.near_zero.prod h).map BTMetric.lipschitz_shift).trans (near.of_eq ?_))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← T.eval, ← T.eval, dilate_shift _ ht, T.solar.map_shift]

theorem sum (hf : T.Follows f x) (hk : T.Follows k z) (h : A.Same B) :
    T.Follows (fun t => S.sum h (f t) (k t)) (T.space.sum h x z) := by
  refine T.follows_of _ _ 0
    (((hf.near_zero.prod hk.near_zero).map (S.lipschitz_sum h)).trans (near.of_eq ?_))
  exact .of_forall fun t => by simp only [← T.eval, ← T.space.sum_dilate, T.solar.map_sum]

theorem mul (hf : T.Follows f x) (hk : T.Follows k z) :
    T.Follows (fun t => S.mul (f t) (k t)) (T.space.mul x z) := by
  refine T.follows_of _ _ 0
    (((hf.near_zero.prod hk.near_zero).map (S.lipschitz_mul A B)).trans (near.of_eq ?_))
  exact .of_forall fun t => by simp only [← T.eval, ← T.space.mul_dilate, T.solar.map_mul]

theorem sup (hf : T.Follows f x) (hg : T.Follows g y) :
    T.Follows (f ⊔ g) (x ⊔ y) :=
  T.follows_of _ _ 0 (((hf.near_zero.prod hg.near_zero).map BTMetric.lipschitz_sup).trans
    (near.symm (T.sup x y)))

theorem inf (hf : T.Follows f x) (hg : T.Follows g y) :
    T.Follows (f ⊓ g) (x ⊓ y) :=
  T.follows_of _ _ 0 (((hf.near_zero.prod hg.near_zero).map BTMetric.lipschitz_inf).trans
    (near.symm (T.inf x y)))

theorem proj {h : A.Same B} {a w} (ha : T.Follows (A := h.sum) a w) :
    T.Follows (fun t => S.proj h (a t)) (T.space.proj h w) :=
  T.follows_of _ _ 0 ((ha.near_zero.map (S.lipschitz_proj h)).trans (near.symm (T.proj h w)))

theorem rest {h : A.Same B} {a w} (ha : T.Follows (A := h.sum) a w) :
    T.Follows (fun t => S.rest h (a t)) (T.space.rest h w) :=
  T.follows_of _ _ 0 ((ha.near_zero.map (S.lipschitz_rest h)).trans (near.symm (T.rest h w)))

end Follows

end OAI.NumberTheory.Langlands.LMS.TitsSystem
