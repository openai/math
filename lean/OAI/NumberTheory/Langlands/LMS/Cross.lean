module

public import OAI.NumberTheory.Langlands.LMS.MixedEnergy
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Cross pairing and tensor distances

`S.cross x y` is the mixed coefficient of squared norm of `S.mul x y`.
Think of it as the inner product between the "central components" of x and y,
with the scalar Hilbert line projection given by rk. Affine on segments,
adds on tensors, averages on sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Langlands
open Langlands.BTMetric

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B E : Row C}

def cross (x : S A) (y : S B) : ℝ := S.mixQ x 0 y 0

theorem dist_mul_zero_sq (x : S A) (y : S B) :
    dist (S.mul x y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 + 2 * S.cross x y := by
  simpa only [cross, S.mul_zero_zero] using S.dist_mul_sq_mixQ x 0 y 0

theorem cross_eq (x : S A) (y : S B) :
    S.cross x y = (dist (S.mul x y) 0 ^ 2 - dist x 0 ^ 2 - dist y 0 ^ 2) / 2 := by
  rw [S.dist_mul_zero_sq]
  ring

theorem cross_comm (x : S A) (y : S B) : S.cross x y = S.cross y x := S.mixQ_comm ..

@[simp] theorem cross_zero_left (A : Row C) (y : S B) : S.cross (0 : S A) y = 0 := by
  rw [cross, mixQ, S.dist_mul_right]
  simp

@[simp] theorem cross_zero_right (x : S A) (B : Row C) : S.cross x (0 : S B) = 0 := by
  rw [S.cross_comm, cross_zero_left]

theorem mixQ_eq (x x' : S A) (y y' : S B) :
    S.mixQ x x' y y' = S.cross x y + S.cross x' y' - S.cross x y' - S.cross x' y := by
  rw [S.mixQ_cocycle_left _ 0, S.mixQ_swap_left x' 0,
    S.mixQ_cocycle_right _ _ _ 0, S.mixQ_cocycle_right x' _ _ 0,
    S.mixQ_swap_right x _ y' 0, S.mixQ_swap_right x' _ y' 0]
  unfold cross
  ring

theorem dist_mul_sq (x x' : S A) (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 +
        2 * (S.cross x y + S.cross x' y' - S.cross x y' - S.cross x' y) := by
  rw [S.dist_mul_sq_mixQ, S.mixQ_eq]

theorem cross_nonneg (x : S A) : 0 ≤ S.cross x x := S.mixQ_nonneg ..

theorem cross_cauchy (x : S A) (y : S B) :
    |S.cross x y| ≤ √(S.cross x x) * √(S.cross y y) :=
  S.mixQ_cauchy ..

theorem abs_cross_le (x : S A) (y : S B) :
    |S.cross x y| ≤ dist x 0 * dist y 0 := S.abs_mixQ_le ..

theorem abs_cross_sub_left (x x' : S A) (y : S B) :
    |S.cross x y - S.cross x' y| ≤ dist x x' * dist y 0 := by
  simpa [mixQ_eq] using S.abs_mixQ_le x x' y 0

theorem abs_cross_sub_right (x : S A) (y y' : S B) :
    |S.cross x y - S.cross x y'| ≤ dist x 0 * dist y y' := by
  rw [S.cross_comm, S.cross_comm x, mul_comm]
  exact S.abs_cross_sub_left ..

theorem continuous_cross (A B : Row C) : Continuous (fun p : S A × S B => S.cross p.1 p.2) := by
  simp only [cross_eq]
  exact (((((S.continuous_mul ..).dist continuous_const).pow _).sub
    ((continuous_fst.dist continuous_const).pow _)).sub
      ((continuous_snd.dist continuous_const).pow _)).div_const _

/-! ## Compatibilities -/

theorem cross_act_left (e : A.Iso E) (x : S A) (y : S B) :
    S.cross (S.act e x) y = S.cross x y := by
  rw [cross, cross, mixQ, mixQ, ← S.dist_act (e.mul (.refl B)) (S.mul x y),
    S.act_mul, S.act_mul, S.act_refl, S.act_zero, S.act_refl, ← S.dist_act e x, S.act_zero]

theorem cross_act_right (e : B.Iso E) (x : S A) (y : S B) :
    S.cross x (S.act e y) = S.cross x y := by
  rw [S.cross_comm, S.cross_act_left, S.cross_comm]

theorem cross_shift_left (x : S A) (y : S B) (t : ℝ) :
    S.cross (shift x t) y = S.cross x y + t * rk y := by
  rw [S.cross_eq, S.cross_eq, S.shift_mul, dist_shift_left_sq, dist_shift_left_sq,
    S.rk_mul]
  simp only [rk_zero, mass]
  ring

theorem cross_shift_right (x : S A) (y : S B) (t : ℝ) :
    S.cross x (shift y t) = S.cross x y + t * rk x := by
  rw [S.cross_comm, S.cross_shift_left, S.cross_comm]

theorem rk_sq_le_cross (x : S A) : rk x ^ 2 ≤ S.cross x x := by
  have h := S.cross_nonneg (shift x (-rk x))
  rw [S.cross_shift_left, S.cross_shift_right, rk_shift, S.mass] at h
  linear_combination h

theorem cross_mul_left (x : S A) (y : S B) (z : S E) :
    S.cross (S.mul x y) z = S.cross x z + S.cross y z := by
  unfold cross
  simpa only [mul_zero_zero] using S.mixQ_mul_left x 0 y 0 z 0

theorem cross_mul_right (x : S A) (y : S B) (z : S E) :
    S.cross x (S.mul y z) = S.cross x y + S.cross x z := by
  unfold cross
  simpa only [mul_zero_zero] using S.mixQ_mul_right x 0 y 0 z 0

theorem cross_sum_left (h : A.Same B) (x : S A) (y : S B) (z : S E) :
    h.sum.dim * S.cross (S.sum h x y) z =
      A.dim * S.cross x z + B.dim * S.cross y z := by
  have hx := S.dist_sum_sq h x 0 y 0
  have hp := S.dist_sum_sq (h.mul (.refl E)) (S.mul x z) 0 (S.mul y z) 0
  have he := S.dist_act (.sumMul h E) (S.mul (S.sum h x y) z) 0
  rw [S.act_sumMul, S.act_zero] at he
  rw [S.sum_zero_zero, he] at hp
  simp only [sum_zero_zero, Row.dim_sum, Row.dim_mul] at hx hp
  rw [Row.dim_sum, S.cross_eq, S.cross_eq, S.cross_eq]
  apply mul_left_cancel₀ E.dim_ne_zero
  linear_combination hp / 2 - E.dim * hx / 2

theorem cross_sum_right (h : B.Same E) (x : S A) (y : S B) (z : S E) :
    h.sum.dim * S.cross x (S.sum h y z) =
      B.dim * S.cross x y + E.dim * S.cross x z := by
  rw [S.cross_comm, S.cross_sum_left, S.cross_comm y, S.cross_comm z]

variable {t : ℝ}

theorem cross_interp_left (x x' : S A) (y : S B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.cross (interp x x' t) y = (1 - t) * S.cross x y + t * S.cross x' y := by
  have h := S.mixQ_interp_left x x' y 0 ht ht'
  simp only [mixQ_eq, cross_zero_right] at h
  linear_combination -h

theorem cross_interp_right (x : S A) (y y' : S B) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.cross x (interp y y' t) = (1 - t) * S.cross x y + t * S.cross x y' := by
  rw [S.cross_comm, S.cross_interp_left _ _ _ ht ht', S.cross_comm y, S.cross_comm y']

/-! ## Simultaneous interpolation -/

private theorem map_interp₂ (f : S A → S B → S E)
    (h : ∀ (x x' : S A) (y y' : S B) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (f x y) (f (interp x x' t) (interp y y' t)) ^ 2 =
        t ^ 2 * dist (f x y) (f x' y') ^ 2)
    (x x' : S A) (y y' : S B) (t : ℝ) :
    f (interp x x' t) (interp y y' t) = interp (f x y) (f x' y') t := by
  rcases le_total t 0 with ht | ht
  · rw [interp_of_nonpos _ _ ht, interp_of_nonpos _ _ ht, interp_of_nonpos _ _ ht]
  rcases le_total 1 t with ht' | ht'
  · rw [interp_of_one_le _ _ ht', interp_of_one_le _ _ ht', interp_of_one_le _ _ ht']
  have s := sub_nonneg.mpr ht'
  apply eq_interp ht ht'
  · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    rw [dist_comm, h _ _ _ _ _ ht ht', mul_pow]
  · apply le_of_sq_le_sq _ (mul_nonneg s dist_nonneg)
    rw [← interp_one_sub x' x, ← interp_one_sub y' y, dist_comm,
      h _ _ _ _ _ s (sub_le_self _ ht), dist_comm, mul_pow]

theorem act_interp (e : A.Iso B) (x y : S A) (t : ℝ) :
    S.act e (interp x y t) = interp (S.act e x) (S.act e y) t :=
  (S.isometry_act e).interp ..

theorem sum_interp (h : A.Same B) (x x' : S A) (y y' : S B) (t : ℝ) :
    S.sum h (interp x x' t) (interp y y' t) =
      interp (S.sum h x y) (S.sum h x' y') t := by
  refine S.map_interp₂ (S.sum h) ?_ x x' y y' t
  intro a b c d r hr hr'
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [S.dist_sum_sq, mul_left_comm h.sum.dim, S.dist_sum_sq, dist_comm a, dist_comm c,
    dist_interp_left a b hr hr', dist_interp_left c d hr hr']
  ring

theorem mul_interp (x x' : S A) (y y' : S B) (t : ℝ) :
    S.mul (interp x x' t) (interp y y' t) = interp (S.mul x y) (S.mul x' y') t := by
  refine S.map_interp₂ S.mul ?_ x x' y y' t
  intro a b c d r hr hr'
  rw [S.dist_mul_sq_mixQ, S.dist_mul_sq_mixQ,
    S.mixQ_interp_left _ _ _ _ hr hr', S.mixQ_interp_right _ _ _ _ hr hr',
    dist_comm a, dist_comm c, dist_interp_left a b hr hr', dist_interp_left c d hr hr']
  ring

end OAI.NumberTheory.Langlands.LMS
