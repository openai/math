module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.Warm.Transverse
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-! # The rebased engine's poles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}

/-- Preservation of a given two-block expression by a symmetry.
We transfer this condition twice through the star head. -/
def Fix {A B R : Row C} (G : LMS C) (e : (A * B).Iso R) (f : R.Iso R)
    (x : ℝ → G A) : Prop :=
  ∀ t, 0 ≤ t →
    G.act f (G.act e (G.mul (x t) 0)) = G.act e (G.mul (x t) 0)

namespace Engine

lemma fix {A B R : Row C} {L : RefSite I → LMS C} (E : Engine n L)
    (e : (A * B).Iso R) (f : R.Iso R) (x : ℝ → E.G A) (y : ℝ → L .gen A)
    (read : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → E.r .gen (dilate s (x t)) = y (s*t))
    (h : Fix (L .gen) e f y) :
    Fix E.G e f x := by
  intro t ht
  refine E.ext fun s hs => ?_
  simp only [← E.G.act_dilate, ← E.G.mul_dilate, dilate_zero,
    Solar.map_act, Solar.map_mul, Solar.map_zero, read hs ht]
  exact h _ (mul_nonneg hs ht)

end Engine

namespace Axis.Warm.Reads

variable {S : Stage C n} {D : Axis S} {W : D.Warm} {E : Engine n W.L}
  (q : W.Reads E) {A B : Row C}

def point (q : W.Reads E) (A) (t : ℝ) : E.G A :=
  (q.pole A t).choose

lemma d (A) (t) : E.ht.d (q.point A t) = 0 := (q.pole A t).choose_spec.1

lemma ray (p) (A) (t) {s : ℝ} (hs : 0 ≤ s) :
    E.r p (dilate s (q.point A t)) = W.path p A (s*t) :=
  (q.pole A t).choose_spec.2 p hs

lemma at_point (p) (A) (t) : E.r p (q.point A t) = W.path p A t := by
  simpa using q.ray p A t zero_le_one

lemma centered (A) (t) : E.G.Centered (q.point A t) := by
  rw [← (E.r .gen).centered_iff, at_point]
  exact W.path_centered ..

lemma zero (A) : q.point A 0 = 0 := by
  rw [← dist_eq_zero, ← (E.r .gen).dist_zero, at_point, W.path_zero, dist_self]

lemma act (e : A.Iso B) (t) :
    E.G.act e (q.point A t) = q.point B t := by
  refine E.ext fun s hs => ?_
  rw [← E.G.act_dilate, Solar.map_act, ray _ _ _ _ hs, ray _ _ _ _ hs, W.path_act]

lemma tensor (A B) (t) :
    q.point (A*B) t = E.G.mul (q.point A t) (q.point B t) := by
  refine E.ext fun s hs => ?_
  rw [← E.G.mul_dilate, Solar.map_mul, ray _ _ _ _ hs, ray _ _ _ _ hs,
    ray _ _ _ _ hs, W.path_mul]

lemma scale (A) (t) {s : ℝ} (hs : 0 ≤ s) :
    dilate s (q.point A t) = q.point A (s*t) := by
  refine E.ext fun r hr => ?_
  rw [dilate_dilate _ hr hs, ray _ _ _ _ (mul_nonneg hr hs), ray _ _ _ _ hr, mul_assoc]

variable [JTheory.{0}]

lemma fix {R} (e : (A * B).Iso R) (f : R.Iso R)
    (h : Fix S.G e f (fun t => dilate t (D A))) :
    Fix E.G e f (q.point A) := by
  refine E.fix e f _ (W.path .gen A) (fun hs _ => q.ray _ _ _ hs) ?_
  intro t ht
  have path : W.path .gen A t = W.w .gen (dilate t (D A)) 0 := by
    have hz := W.heat .gen (0 : S.G A) 0 ht
    rw [Axis.heat, Solar.flow, (S.sun .gen).laws.dir_ray, S.sun_gen, add_zero] at hz
    exact hz.symm
  rw [path, ← W.zero, ← W.mul, ← W.act, ← W.act]
  congr 1
  exact h t ht

lemma dist_eq (A) (t u) :
    dist (q.point A t) (q.point A u) = |t-u| * dist (D A) 0 := by
  refine tendsto_nhds_unique (E.star ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [ray _ _ _ _ hs.le, ray _ _ _ _ hs.le, path, W.dist_line,
    ← mul_sub, abs_mul, abs_of_pos hs, mul_assoc, mul_div_cancel_left₀ _ hs.ne']

lemma norm_one (A) : dist (q.point A 1) 0 = dist (D A) 0 := by
  simpa [q.zero] using q.dist_eq A 1 0

lemma parallel {z : E.G A}
    (hz : ∀ s : ℝ, 0 ≤ s → ∃ x, E.r .gen (dilate s z) = W.w .gen x 0)
    (t : ℝ) :
    dist z (q.point A t) ^ 2 + dist z (q.point A (-t)) ^ 2 =
      2 * dist z 0 ^ 2 + 2 * t ^ 2 * dist (q.point A 1) 0 ^ 2 := by
  refine tendsto_nhds_unique (((E.star ..).pow _).add ((E.star ..).pow _))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  obtain ⟨x, hx⟩ := hz s hs.le
  rw [div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero _ hs.ne')]
  rw [ray _ _ _ _ hs.le, ray _ _ _ _ hs.le, mul_neg, hx, W.parallel_dist,
    ← hx, Solar.dist_zero, dist_dilate_zero _ hs.le, ← q.at_point, Solar.dist_zero]
  ring

end Axis.Warm.Reads
end OAI.NumberTheory.Langlands.LMS.ScreenProof
