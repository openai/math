module

public import OAI.NumberTheory.Langlands.LMS.TestMul
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Split tests describe lines through zero, of fixed speed. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS
open BTMetric

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C}
variable {b b' : Bool} (S : LMS C b) (T : LMS C b')

/-! ## Norm variants -/

@[simp] theorem dist_act_zero (e : A.Iso B) (x : S A) :
    dist (S.act e x) 0 = dist x 0 := by
  simpa only [S.act_zero] using S.dist_act e x 0

theorem dist_sum_zero_sq (h : A.Same B) (x : S A) (y : S B) :
    h.sum.dim * dist (S.sum h x y) 0 ^ 2 = A.dim * dist x 0 ^ 2 + B.dim * dist y 0 ^ 2 := by
  simpa only [S.sum_zero_zero] using S.dist_sum_sq h x 0 y 0

theorem dist_shift_zero_sq (x : S A) (t : ℝ) :
    dist (shift x t) 0 ^ 2 = dist x 0 ^ 2 + 2 * t * rk x + t ^ 2 := by
  rw [dist_shift_left_sq, S.mass, one_mul, S.rk_zero, sub_zero]

namespace Test

/-! ## Geodesic property -/

theorem rk_path_eq (m : Test A) (t : ℝ) :
    rk (m.path S t) = t * rk (m.eval T) := by
  induction m with
  | zero => simp
  | shift _ _ ih =>
    simp only [path_shift, eval, rk_shift, S.mass, T.mass, one_mul, ih, mul_add]
  | sum h _ _ i j =>
    apply mul_left_cancel₀ h.sum.dim_ne_zero
    rw [mul_left_comm _ t, path_sum, eval, S.rk_sum, T.rk_sum, i, j]
    ring
  | act _ _ ih => rw [path_act, eval, S.rk_act, T.rk_act, ih]

theorem rk_path (m : Test A) (t : ℝ) : rk (m.path S t) = t * rk (m.eval S) :=
  m.rk_path_eq S S t

theorem rk_eval_eq (m : Test A) : rk (m.eval S) = rk (m.eval T) := by
  simpa only [path_one, one_mul] using m.rk_path_eq S T 1

private theorem dist_sq_aux (m : Test A) (s t : ℝ) :
    dist (m.path S s) (m.path S t) ^ 2 = (s - t) ^ 2 * dist (m.eval T) 0 ^ 2 := by
  induction m with
  | zero => simp
  | shift _ _ ih =>
    rw [path_shift, path_shift, eval, T.dist_shift_zero_sq,
      dist_shift_left_sq, dist_shift_right_sq, rk_shift, S.mass, ih,
      rk_path_eq S T, rk_path_eq S T]
    ring
  | sum h _ _ i j =>
    apply mul_left_cancel₀ h.sum.dim_ne_zero
    rw [mul_left_comm _ ((s - t) ^ 2), path_sum, path_sum, eval, S.dist_sum_sq, T.dist_sum_zero_sq,
      i, j]
    ring
  | act _ _ ih => rw [path_act, path_act, eval, S.dist_act, T.dist_act_zero, ih]


theorem dist_path_eq (m : Test A) (s t : ℝ) :
    dist (m.path S s) (m.path S t) = |s - t| * dist (m.eval T) 0 := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs, dist_sq_aux S T]

theorem dist_path (m : Test A) (s t : ℝ) :
    dist (m.path S s) (m.path S t) = |s - t| * dist (m.eval S) 0 :=
  m.dist_path_eq S S s t

theorem dist_eval_eq (m : Test A) : dist (m.eval S) 0 = dist (m.eval T) 0 := by
  simpa using m.dist_path_eq S T 1 0

theorem dist_path_zero (m : Test A) (s : ℝ) :
    dist (m.path S s) 0 = |s| * dist (m.eval S) 0 := by
  simpa using m.dist_path S s 0

theorem isGeoLine (m : Test A) : IsGeoLine (m.path S) := by
  intro s t
  rw [path_one, path_at_zero, dist_path]

theorem isGeoRay (m : Test A) : IsGeoRay (m.path S) :=
  fun {_ _} _ _ => m.isGeoLine S _ _

theorem dilate_eval (U : LMS C) [U.Cone] (m : Test A) {t : ℝ} (ht : 0 ≤ t) :
    dilate t (m.eval U) = m.path U t := by
  symm
  apply IsRadialPoint.eq _ ht
  refine ⟨by rw [dist_path_zero, abs_of_nonneg ht], ?_⟩
  simpa only [path_one] using m.dist_path U t 1


/-! ## Scalar bounds -/

/-- An a priori scalar radius. -/
@[simp] def radius : {A : Row C} → Test A → ℝ
  | _, .zero _ => 0
  | _, .shift m t => m.radius + |t|
  | _, .sum _ m n => max m.radius n.radius
  | _, .act _ m => m.radius

theorem radius_nonneg (m : Test A) : 0 ≤ m.radius := by
  induction m with
  | zero => simp
  | shift _ _ i => exact add_nonneg i (abs_nonneg _)
  | sum _ _ _ i _ => exact le_max_of_le_left i
  | act _ _ i => exact i

@[simp] theorem radius_scale (m : Test A) (s : ℝ) :
    (m.scale s).radius = |s| * m.radius := by
  induction m <;> simp_all [abs_mul, mul_add, mul_max_of_nonneg _ _ (abs_nonneg s)]

theorem bounds (m : Test A) (r : ℝ) (hr : m.radius ≤ r) :
    BT.shift 0 (-r) ≤ m.eval S ∧ m.eval S ≤ BT.shift 0 r := by
  induction m generalizing r with
  | zero =>
    rw [radius] at hr
    exact ⟨shift_le 0 (neg_nonpos.mpr hr), le_shift 0 hr⟩
  | act e m i =>
    rw [radius] at hr
    obtain ⟨lo, hi⟩ := i r hr
    simpa only [eval, S.act_shift, S.act_zero] using
      And.intro (S.act_mono e lo) (S.act_mono e hi)
  | sum h m n i j =>
    rw [radius, max_le_iff] at hr
    obtain ⟨lo, hi⟩ := i r hr.1
    obtain ⟨lo', hi'⟩ := j r hr.2
    simpa only [eval, S.sum_shift, S.sum_zero_zero] using
      And.intro (S.sum_mono h lo lo') (S.sum_mono h hi hi')
  | shift m t i =>
    rw [radius] at hr
    obtain ⟨lo, hi⟩ := i m.radius le_rfl
    rw [eval]
    constructor
    · rw [le_shift_iff, shift_shift]
      exact le_trans (shift_mono le_rfl (by linarith [neg_le_abs t])) lo
    · rw [shift_le_iff, shift_shift]
      exact hi.trans (shift_mono le_rfl (by linarith [le_abs_self t]))

theorem path_bounds (m : Test A) {t : ℝ} (ht : 0 ≤ t) :
    BT.shift 0 (-(t * m.radius)) ≤ m.path S t ∧ m.path S t ≤ BT.shift 0 (t * m.radius) :=
  (m.scale t).bounds S _ (by rw [radius_scale, abs_of_nonneg ht])

end Test

theorem Split.isScalarBound {S : LMS C b} {x : S A} (hx : S.Split x) : IsScalarBound 0 x := by
  obtain ⟨m, rfl⟩ := hx.exists_test
  exact ⟨_, m.bounds S _ le_rfl⟩

theorem Split.dilate {U : LMS C} [U.Cone] {x : U A} (hx : U.Split x)
    {t : ℝ} (ht : 0 ≤ t) : U.Split (dilate t x) := by
  obtain ⟨m, rfl⟩ := hx.exists_test
  rw [m.dilate_eval U ht]
  exact Test.split _ _


/-! ## Centering -/

theorem Split.dist_mul_sq {S : LMS C b} {x : S A} (hx : S.Split x) (y : S B) :
    dist (S.mul x y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 + 2 * rk x * rk y := by
  induction hx with
  | zero A =>
    have e := S.dist_mul_right (0 : S A) y 0
    rw [S.mul_zero_zero] at e
    rw [e, dist_self, S.rk_zero]
    ring
  | shift _ t i =>
    rw [S.shift_mul, S.dist_shift_zero_sq, S.dist_shift_zero_sq, i, S.rk_mul, rk_shift, S.mass]
    ring
  | @act _ _ x _ e i =>
    have : S.act (e.mul (.refl B)) (S.mul x y) = S.mul (S.act e x) y := by
      rw [S.act_mul, S.act_refl]
    rw [← this, S.dist_act_zero, S.dist_act_zero, S.rk_act, i]
  | @sum A D x z _ _ h i j =>
    let k := h.mul (.refl B)
    rw [← S.dist_act_zero (.sumMul h B) (S.mul _ y), S.act_sumMul]
    apply mul_left_cancel₀ k.sum.dim_ne_zero
    rw [S.dist_sum_zero_sq, i, j]
    have dk : k.sum.dim = h.sum.dim * B.dim := by
      simp [add_mul]
    rw [dk, Row.dim_mul, Row.dim_mul]
    linear_combination
      - B.dim * S.dist_sum_zero_sq h x z -
      2 * B.dim * rk y * S.rk_sum h x z -
      B.dim * dist y 0 ^ 2 * Row.dim_sum h

theorem Split.centered {S : LMS C b} {x : S A} (hx : S.Split x)
    (hx0 : rk x = 0) : S.Centered x := by
  rw [Centered, hx.dist_mul_sq, hx0, mul_zero, add_zero, two_mul]

end OAI.NumberTheory.Langlands.LMS
