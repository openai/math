module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.Tits.TitsBT
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# LMS operations at infinity

Act, sum, and tensor send simultaneous rays to rays. The direction is
independent of base points.
-/

public section
namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

theorem exists_ray_of_interp {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    (x : X) (f : ℝ → X)
    (h : ∀ s t, 0 ≤ s → s ≤ t → interp x (f t) (s/t) = f s) :
    ∃ ξ : Tits X, ∀ s, 0 ≤ s → ξ.ray x s = f s := by
  have hc : RayCoherent x f := by
    intro ε hε
    filter_upwards [eventually_ge_atTop 0] with s hs t ht
    rw [h _ _ hs ht, dist_self]
    positivity
  obtain ⟨ξ,hξ⟩ := hc.tracked
  refine ⟨ξ, fun s hs => tendsto_nhds_unique (hξ.raycast x hs)
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop s] with t ht using (h _ _ hs ht).symm

namespace LMS

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B D : Row C}

private theorem end_exists (F : S A → S B → S D)
    (hd : ∀ x y a b, dist (F x a) (F y b) ≤ dist x y + dist a b)
    (hi : ∀ x y a b t, F (interp x y t) (interp a b t) = interp (F x a) (F y b) t)
    (ξ : Tits (S A)) (η : Tits (S B)) :
    ∃ ζ : Tits (S D), ∀ x a t, ζ.ray (F x a) t = F (ξ.ray x t) (η.ray a t) := by
  let f x a t := F (ξ.ray x t) (η.ray a t)
  have h x a s t (hs : 0 ≤ s) (ht : s ≤ t) :
      interp (F x a) (f x a t) (s/t) = f x a s := by
    rw [← hi, ξ.interp_ray_div x hs ht, η.interp_ray_div a hs ht]
  obtain ⟨ζ,hζ⟩ := exists_ray_of_interp _ _ (h 0 0)
  refine ⟨ζ, fun x a s => ?_⟩
  rcases le_total s 0 with hs | hs
  · rw [Tits.ray_nonpos _ _ hs, Tits.ray_nonpos _ _ hs, Tits.ray_nonpos _ _ hs]
  have ht : ζ.Tracks (f x a) := by
    apply Tits.tracks ζ (F 0 0)
    refine squeeze_zero' ?_ ?_
      ((tendsto_const_nhds (x := dist x 0 + dist a 0)).div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hζ t ht.le]
    exact div_le_div_of_nonneg_right
      ((hd ..).trans (add_le_add (ξ.ray_dist_le ..) (η.ray_dist_le ..))) ht.le
  exact tendsto_nhds_unique (ht.raycast (F x a) hs)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun t ht => (h _ _ _ _ hs ht).symm))

section act
variable (e : A.Iso B) (ξ : Tits (S A))

private theorem act_exists : ∃ ζ : Tits (S B), ∀ x t,
    ζ.ray (S.act e x) t = S.act e (ξ.ray x t) := by
  obtain ⟨ζ,hζ⟩ := S.end_exists (fun x _ => S.act e x)
    (fun x y a b => by rw [S.dist_act]; exact le_add_of_nonneg_right dist_nonneg)
    (fun _ _ _ _ _ => S.act_interp ..) ξ ξ
  exact ⟨ζ, fun x => hζ x x⟩

noncomputable def actEnd : Tits (S B) := (S.act_exists e ξ).choose

theorem actEnd_ray (x : S A) (t : ℝ) :
    (S.actEnd e ξ).ray (S.act e x) t = S.act e (ξ.ray x t) :=
  (S.act_exists e ξ).choose_spec _ _

theorem actEnd_ray_zero (t : ℝ) : (S.actEnd e ξ).ray 0 t = S.act e (ξ.ray 0 t) := by
  simpa using S.actEnd_ray e ξ 0 t

end act

theorem sum_nonexp (h : A.Same B) (x x' : S A) (y y' : S B) :
    dist (S.sum h x y) (S.sum h x' y') ≤ dist x x' + dist y y' :=
  (S.dist_sum_le ..).trans <| max_le (le_add_of_nonneg_right dist_nonneg)
    (le_add_of_nonneg_left dist_nonneg)

section
variable (h : A.Same B) (ξ : Tits (S A)) (η : Tits (S B))

noncomputable def sumEnd : Tits (S h.sum) :=
  (S.end_exists _ (S.sum_nonexp h) (S.sum_interp h) ξ η).choose

theorem sumEnd_ray (x : S A) (y : S B) (t : ℝ) :
    (S.sumEnd h ξ η).ray (S.sum h x y) t = S.sum h (ξ.ray x t) (η.ray y t) :=
  (S.end_exists _ (S.sum_nonexp h) (S.sum_interp h) ξ η).choose_spec ..

theorem sumEnd_ray_zero (t : ℝ) :
    (S.sumEnd h ξ η).ray 0 t = S.sum h (ξ.ray 0 t) (η.ray 0 t) := by
  simpa using S.sumEnd_ray h ξ η 0 0 t

end

section
variable (ξ : Tits (S A)) (η : Tits (S B))

noncomputable def mulEnd : Tits (S (A * B)) :=
  (S.end_exists _ S.dist_mul_le S.mul_interp ξ η).choose

theorem mulEnd_ray (x : S A) (y : S B) (t : ℝ) :
    (S.mulEnd ξ η).ray (S.mul x y) t = S.mul (ξ.ray x t) (η.ray y t) :=
  (S.end_exists _ S.dist_mul_le S.mul_interp ξ η).choose_spec ..

theorem mulEnd_ray_zero (t : ℝ) :
    (S.mulEnd ξ η).ray 0 t = S.mul (ξ.ray 0 t) (η.ray 0 t) := by
  simpa using S.mulEnd_ray ξ η 0 0 t

end

variable {ξ : Tits (S A)} {η : Tits (S B)} {f : ℝ → S A} {g : ℝ → S B}

theorem tracks_act (e : A.Iso B) (hf : ξ.Tracks f) :
    (S.actEnd e ξ).Tracks (fun t => S.act e (f t)) := by
  apply Tits.tracks _ 0
  simpa only [S.actEnd_ray_zero, S.dist_act] using hf 0

theorem tracks_sum (h : A.Same B) (hf : ξ.Tracks f) (hg : η.Tracks g) :
    (S.sumEnd h ξ η).Tracks (fun t => S.sum h (f t) (g t)) := by
  apply Tits.tracks _ 0
  have k := (hf 0).add (hg 0)
  rw [add_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div, sumEnd_ray_zero]
  exact div_le_div_of_nonneg_right (S.sum_nonexp ..) ht.le

theorem tracks_mul (hf : ξ.Tracks f) (hg : η.Tracks g) :
    (S.mulEnd ξ η).Tracks (fun t => S.mul (f t) (g t)) := by
  apply Tits.tracks _ 0
  have k := (hf 0).add (hg 0)
  rw [add_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div, mulEnd_ray_zero]
  exact div_le_div_of_nonneg_right (S.dist_mul_le ..) ht.le

end LMS
end OAI.NumberTheory.Langlands
