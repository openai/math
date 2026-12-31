module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Issue
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.TestMul
import OAI.Geometry.Langlands.BTDilations

/-! # Elementary geometry for pricing -/

namespace OAI.NumberTheory.Langlands.LMS.Pricing

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

theorem deterministic {x : S A} (h : ∀ {B} (y : S B), S.cross x y = rk x * rk y) : Det x := by
  rw [Det, S.centered_iff, S.cross_shift_left, h]
  ring

theorem det_sum {x : S A} {y : S B} (hx : Det x) (hy : Det y) (h : A.Same B) :
    Det (S.sum h x y) := by
  apply deterministic
  intro E z
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [S.cross_sum_left, S.cross_eq_of_centered_shift x hx,
    S.cross_eq_of_centered_shift y hy, ← mul_assoc h.sum.dim, S.rk_sum]
  ring

public theorem det_split {x : S A} (h : S.Split x) : Det x := by
  induction h with
  | zero _ => simp [Det]
  | shift _ _ ih =>
    simpa [Det, shift_shift, rk_shift] using ih
  | act _ e ih =>
    rw [Det, S.rk_act, ← S.act_shift]
    exact Centered.act ih e
  | sum _ _ h ih ih' => exact det_sum S ih ih' h

public theorem geom : Geometry S where
  split := det_split S
  split_mul := Split.mul
  scalar_rank r := by simp [rk_shift]
  mul hx hy := by
    rw [Det, S.rk_mul, neg_add, ← S.shift_mul_shift]
    exact Centered.mul hx hy
  sum := det_sum S
  dist_act := S.dist_act
  dist_spec := S.dist_mul_left
  mul_shift := S.mul_shift
  dist_sum h x x' y y' := by
    apply mul_left_cancel₀ h.sum.dim_ne_zero
    rw [S.dist_sum_sq, mul_add, p, q, ← mul_assoc h.sum.dim, ← mul_assoc h.sum.dim,
      mul_div_cancel₀ _ h.sum.dim_ne_zero, mul_div_cancel₀ _ h.sum.dim_ne_zero]
  dist_mul {A B x x'} hx y y' := by
    rw [S.dist_mul_sq]
    simp only [S.cross_eq_of_centered_shift x hx.left,
      S.cross_eq_of_centered_shift x' hx.right, hx.rank]
    ring
  spread_zero _ := by simp [spread]
  spread_mul hx _ := by
    unfold spread
    rw [S.rk_mul, neg_add, ← S.shift_mul_shift, S.dist_mul_zero_sq,
      Centered.cross_left (det_split S hx)]
    ring

public theorem cov_add : CovAdd S := by
  intro A B x y m n hm hn
  unfold cov
  rw [S.rk_mul, S.rk_mul, S.pairing_mul, S.cross_comm x,
    S.cross_eq_of_centered_shift _ (det_split S hn),
    S.cross_eq_of_centered_shift _ (det_split S hm)]
  ring

public theorem lever (C : Ac) [Tensor C] [Rows C] : Lever C := ⟨geom, cov_add⟩

open Height

theorem torque_sq (x : S A) : torque x ^ 2 = 2 * (dist x 0 ^ 2 - S.cross x x) := by
  simp only [torque, S.dist_mul_sq, S.cross_zero_right, S.cross_zero_left, dist_comm 0 x]
  ring

public theorem torqueLaws (C : Ac) [Tensor C] [Rows C] : TorqueLaws C where
  act {T} _ _ e z := by
    unfold torque
    rw [← T.act_zero e, ← T.act_mul, ← T.act_mul, T.dist_act]
  double {T} _ z := by
    rw [torque_sq, torque_sq, T.dist_mul_zero_sq, T.cross_mul_left, T.cross_mul_right]
    ring
  dist_pad x y := dist_mul_left _ x y _

theorem midpoint_rank (x y : S A) : rk (interp x y (1 / 2)) =
    (1 - 1 / 2) * rk x + 1 / 2 * rk y := by
  simpa [S.cross_shift_right] using
    S.cross_interp_left x y (shift (0 : S A) 1) (t := 1 / 2) (by norm_num) (by norm_num)

variable [S.Cone]

theorem midpoint_shift (x y : S A) (c : ℝ) :
    interp x (shift y c) (1 / 2) = shift (interp x y (1 / 2)) (1 / 2 * c) := by
  have := congrArg (S.act (.mulOne A)) (S.mul_interp x y 0 (shift 0 c) (1 / 2))
  have hr : 0 ≤ (1 / 2 : ℝ) := by norm_num
  rw [interp_zero_left _ hr (by norm_num), dilate_shift _ hr, dilate_zero,
    S.act_interp, S.mul_shift, S.mul_shift, S.act_shift, S.act_shift,
    S.act_mulOne, S.act_mulOne, S.act_mulOne] at this
  exact this.symm

theorem rank (x : S A) (r : ℝ) (hr : 0 ≤ r) : rk (dilate r x) = r * rk x := by
  simpa using rk_dilate x hr

public theorem pushLaws : PushLaws S where
  rank hw x m := by
    rw [push, coneAdd, rank _ _ _ (by norm_num), midpoint_rank, rank _ _ _ hw]
    ring
  step hw x m t := by
    unfold push coneAdd
    rw [dilate_shift _ hw, midpoint_shift, dilate_shift _ (by norm_num)]
    congr 1
    ring
  act e w x m := by simp [push, coneAdd, S.act_dilate, S.act_interp]
  sum h w x m y b := by simp [push, coneAdd, S.sum_dilate, S.sum_interp]
  mul w x m y b := by simp [push, coneAdd, S.mul_dilate, S.mul_interp]

end OAI.NumberTheory.Langlands.LMS.Pricing
