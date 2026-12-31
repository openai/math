module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.Tactic.LinearCombination

/-! Basic formulas for the LMS operations. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS
open MeasureTheory

variable {C : Ac} [Tensor C] [Rows C] {tight : Bool}
variable (S : LMS C tight) {A B : Row C}

/-! ## Row isomorphisms -/

@[simp] theorem act_act_symm (e : A.Iso B) (y : S B) :
    S.act e (S.act e.symm y) = y := by
  rw [← S.act_trans, e.symm_trans_self, S.act_refl]

@[simp] theorem act_symm_act (e : A.Iso B) (x : S A) :
    S.act e.symm (S.act e x) = x := by
  rw [← S.act_trans, e.self_trans_symm, S.act_refl]

@[simp] theorem act_le_act (e : A.Iso B) {x y : S A} :
    S.act e x ≤ S.act e y ↔ x ≤ y :=
  ⟨fun h => by simpa using S.act_mono e.symm h, fun h => S.act_mono e h⟩

theorem act_injective (e : A.Iso B) : Function.Injective (S.act e) :=
  Function.LeftInverse.injective (S.act_symm_act e)

theorem act_surjective (e : A.Iso B) : Function.Surjective (S.act e) :=
  Function.RightInverse.surjective (S.act_act_symm e)

@[simp] theorem act_inj (e : A.Iso B) {x y : S A} :
    S.act e x = S.act e y ↔ x = y :=
  (S.act_injective e).eq_iff

def actIso (e : A.Iso B) : S A ≃o S B where
  toFun := S.act e
  invFun := S.act e.symm
  left_inv := S.act_symm_act e
  right_inv := S.act_act_symm e
  map_rel_iff' := S.act_le_act e

@[simp] theorem actIso_apply (e : A.Iso B) (x : S A) : S.actIso e x = S.act e x := rfl
@[simp] theorem actIso_symm (e : A.Iso B) : (S.actIso e).symm = S.actIso e.symm := rfl

theorem act_sup (e : A.Iso B) (x y : S A) : S.act e (x ⊔ y) = S.act e x ⊔ S.act e y :=
  (S.actIso e).map_sup x y

theorem act_inf (e : A.Iso B) (x y : S A) : S.act e (x ⊓ y) = S.act e x ⊓ S.act e y :=
  (S.actIso e).map_inf x y

@[simp] theorem gap_act (e : A.Iso B) (x y : S A) :
    gap (S.act e x) (S.act e y) = gap x y := by
  simp only [gap_eq, ← S.act_sup, S.rk_act]

@[simp] theorem sqGap_act (e : A.Iso B) (x y : S A) :
    sqGap (S.act e x) (S.act e y) = sqGap x y := by
  simp only [sqGap, ← S.act_shift, S.gap_act]

@[simp] theorem dist_act (e : A.Iso B) (x y : S A) :
    dist (S.act e x) (S.act e y) = dist x y := by
  simp only [dist_eq_d₂, d₂, ← S.act_shift, S.gap_act]

theorem isometry_act (e : A.Iso B) : Isometry (S.act e) :=
  Isometry.of_dist_eq (S.dist_act e)

theorem continuous_act (e : A.Iso B) : Continuous (S.act e) :=
  (S.isometry_act e).continuous

/-! ## Binary sums -/

section

variable (h : A.Same B)

theorem gap_sum (x x' : S A) (y y' : S B) :
    h.sum.dim * gap (S.sum h x y) (S.sum h x' y') =
      A.dim * gap x x' + B.dim * gap y y' := by
  simp only [gap_eq, ← S.sum_sup, mul_sub, S.rk_sum]
  ring

@[simp] theorem sum_le_sum {x x' : S A} {y y' : S B} :
    S.sum h x y ≤ S.sum h x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  simp only [← gap_eq_zero]
  rw [← mul_eq_zero_iff_left h.sum.dim_ne_zero, S.gap_sum,
    add_eq_zero_iff_of_nonneg
      (mul_nonneg A.dim_pos.le (gap_nonneg x x')) (mul_nonneg B.dim_pos.le (gap_nonneg y y')),
    mul_eq_zero_iff_left A.dim_ne_zero, mul_eq_zero_iff_left B.dim_ne_zero]

theorem sum_mono {x x' : S A} {y y' : S B} (hx : x ≤ x') (hy : y ≤ y') :
    S.sum h x y ≤ S.sum h x' y' :=
  (S.sum_le_sum h).mpr ⟨hx, hy⟩

@[simp] theorem sum_inj {x x' : S A} {y y' : S B} :
    S.sum h x y = S.sum h x' y' ↔ x = x' ∧ y = y' := by
  simp only [le_antisymm_iff, S.sum_le_sum]
  exact and_and_and_comm

theorem sum_inf (x x' : S A) (y y' : S B) :
    S.sum h (x ⊓ x') (y ⊓ y') = S.sum h x y ⊓ S.sum h x' y' := by
  apply eq_of_le_of_rk_ge
    (le_inf (S.sum_mono h inf_le_left inf_le_left) (S.sum_mono h inf_le_right inf_le_right))
  apply le_of_eq
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [S.rk_sum]
  have g := S.gap_sum h x x' y y'
  simp only [gap, mul_sub, S.rk_sum] at g
  linear_combination -g

theorem sqGap_sum (x x' : S A) (y y' : S B) :
    h.sum.dim * sqGap (S.sum h x y) (S.sum h x' y') =
      A.dim * sqGap x x' + B.dim * sqGap y y' := by
  unfold sqGap
  rw [mul_left_comm h.sum.dim, mul_left_comm A.dim, mul_left_comm B.dim, ← mul_add]
  congr 1
  simp only [← integral_const_mul, ← S.sum_shift, S.gap_sum]
  exact integral_add ((integrableOn_gap_shift x x' 0).const_mul A.dim)
    ((integrableOn_gap_shift y y' 0).const_mul B.dim)

theorem dist_sum_sq (x x' : S A) (y y' : S B) :
    h.sum.dim * dist (S.sum h x y) (S.sum h x' y') ^ 2 =
      A.dim * dist x x' ^ 2 + B.dim * dist y y' ^ 2 := by
  simp only [BTMetric.dist_sq, mul_add, S.sqGap_sum]
  exact add_add_add_comm ..

theorem dist_sum_le (x x' : S A) (y y' : S B) :
    dist (S.sum h x y) (S.sum h x' y') ≤ max (dist x x') (dist y y') := by
  apply le_of_sq_le_sq _ (le_max_of_le_left dist_nonneg)
  rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, S.dist_sum_sq, Row.dim_sum, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_left ..) _) A.dim_pos.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_right ..) _) B.dim_pos.le)


theorem lipschitz_sum : LipschitzWith 1 (fun p : S A × S B => S.sum h p.1 p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact S.dist_sum_le h ..

theorem continuous_sum : Continuous (fun p : S A × S B => S.sum h p.1 p.2) :=
  (S.lipschitz_sum h).continuous

end

/-! ## Products

Here suffixes `_left`, `_right` refer to the **varying** argument, as in `mul_sup_left`.
-/

theorem mul_shift (x : S A) (y : S B) (t : ℝ) :
    S.mul x (shift y t) = shift (S.mul x y) t := by
  apply S.act_injective (.mulComm A B)
  rw [S.act_mulComm, S.act_shift, S.act_mulComm, S.shift_mul]

theorem shift_mul_shift (x : S A) (y : S B) (s t : ℝ) :
    S.mul (shift x s) (shift y t) = shift (S.mul x y) (s + t) := by
  rw [S.mul_shift, S.shift_mul, shift_shift]

theorem mul_sup_right (x : S A) (y y' : S B) :
    S.mul x (y ⊔ y') = S.mul x y ⊔ S.mul x y' := by
  apply S.act_injective (.mulComm A B)
  simp only [S.act_sup, S.act_mulComm, S.mul_sup_left]

@[simp] theorem gap_mul_left (x x' : S A) (y : S B) :
    gap (S.mul x y) (S.mul x' y) = gap x x' := by
  rw [gap_eq, gap_eq, ← S.mul_sup_left, S.rk_mul, S.rk_mul, add_sub_add_right_eq_sub]


@[simp] theorem gap_mul_right (x : S A) (y y' : S B) :
    gap (S.mul x y) (S.mul x y') = gap y y' := by
  rw [← S.gap_act (.mulComm ..), S.act_mulComm, S.act_mulComm, S.gap_mul_left]

@[simp] theorem mul_le_mul_left_iff {x x' : S A} (y : S B) :
    S.mul x y ≤ S.mul x' y ↔ x ≤ x' := by
  rw [← gap_eq_zero, S.gap_mul_left, gap_eq_zero]

@[simp] theorem mul_le_mul_right_iff (x : S A) {y y' : S B} :
    S.mul x y ≤ S.mul x y' ↔ y ≤ y' := by
  rw [← gap_eq_zero, S.gap_mul_right, gap_eq_zero]

theorem mul_mono {x x' : S A} {y y' : S B} (hx : x ≤ x') (hy : y ≤ y') :
    S.mul x y ≤ S.mul x' y' :=
  ((S.mul_le_mul_left_iff _).mpr hx).trans ((S.mul_le_mul_right_iff _).mpr hy)

@[simp] theorem mul_inj_left {x x' : S A} (y : S B) :
    S.mul x y = S.mul x' y ↔ x = x' := by
  simp only [le_antisymm_iff, S.mul_le_mul_left_iff]

@[simp] theorem mul_inj_right (x : S A) {y y' : S B} :
    S.mul x y = S.mul x y' ↔ y = y' := by
  simp only [le_antisymm_iff, S.mul_le_mul_right_iff]

theorem mul_inf_left (x x' : S A) (y : S B) :
    S.mul (x ⊓ x') y = S.mul x y ⊓ S.mul x' y := by
  apply eq_of_le_of_rk_ge
    (le_inf (S.mul_mono inf_le_left le_rfl) (S.mul_mono inf_le_right le_rfl))
  rw [S.rk_mul]
  have g := S.gap_mul_left x x' y
  simp only [gap, S.rk_mul] at g
  linear_combination -g

theorem mul_inf_right (x : S A) (y y' : S B) :
    S.mul x (y ⊓ y') = S.mul x y ⊓ S.mul x y' := by
  apply S.act_injective (.mulComm A B)
  simp only [S.act_inf, S.act_mulComm, S.mul_inf_left]

@[simp] theorem sqGap_mul_left (x x' : S A) (y : S B) :
    sqGap (S.mul x y) (S.mul x' y) = sqGap x x' := by
  simp only [sqGap, ← S.shift_mul, S.gap_mul_left]

@[simp] theorem sqGap_mul_right (x : S A) (y y' : S B) :
    sqGap (S.mul x y) (S.mul x y') = sqGap y y' := by
  simp only [sqGap, ← S.mul_shift, S.gap_mul_right]

@[simp] theorem dist_mul_left (x x' : S A) (y : S B) :
    dist (S.mul x y) (S.mul x' y) = dist x x' := by
  simp only [dist_eq_d₂, d₂, ← S.shift_mul, S.gap_mul_left]

@[simp] theorem dist_mul_right (x : S A) (y y' : S B) :
    dist (S.mul x y) (S.mul x y') = dist y y' := by
  simp only [dist_eq_d₂, d₂, ← S.mul_shift, S.gap_mul_right]


theorem isometry_mul_left (A : Row C) (y : S B) :
    Isometry (fun x : S A => S.mul x y) :=
  Isometry.of_dist_eq (fun x x' => S.dist_mul_left x x' y)

theorem isometry_mul_right (x : S A) (B : Row C) :
    Isometry (fun y : S B => S.mul x y) :=
  Isometry.of_dist_eq (S.dist_mul_right x)

theorem dist_mul_le (x x' : S A) (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ≤ dist x x' + dist y y' := by
  simpa only [S.dist_mul_left, S.dist_mul_right] using
    dist_triangle (S.mul x y) (S.mul x' y) (S.mul x' y')

theorem lipschitz_mul (A B : Row C) : LipschitzWith 2 (fun p : S A × S B => S.mul p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun x y => (S.dist_mul_le ..).trans ?_
  rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem continuous_mul (A B : Row C) :
    Continuous (fun p : S A × S B => S.mul p.1 p.2) :=
  (S.lipschitz_mul A B).continuous

end OAI.NumberTheory.Langlands.LMS

