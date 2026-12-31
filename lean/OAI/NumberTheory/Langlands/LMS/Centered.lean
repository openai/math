module

public import OAI.NumberTheory.Langlands.LMS.Cross
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Centering

Characterization and stability of the centered locus via the cross pairing.
Also formulas under purity, and for dilations.
-/

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

private theorem map_dilate [S.Cone] {E : Row C} (f : S A → S B → S E)
    (h : ∀ x y r, f (interp 0 x r) (interp 0 y r) = interp 0 (f x y) r)
    (x y) (t : ℝ) : f (dilate t x) (dilate t y) = dilate t (f x y) := by
  have g (a b) (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) :
      f (dilate r a) (dilate r b) = dilate r (f a b) := by
    simpa only [interp_zero_left _ p q] using h a b r
  rw [← dilate_clamp t, ← dilate_clamp t y, ← dilate_clamp t (f x y)]
  set s := max t 0
  have p : 0 ≤ s := le_max_right ..
  rcases le_total s 1 with k | k
  · exact g x y s p k
  have l := inv_nonneg.mpr p
  have n := (lt_of_lt_of_le zero_lt_one k).ne'
  have m := g (dilate s x) (dilate s y) _ l (inv_le_one_of_one_le₀ k)
  simp only [dilate_dilate _ l p, inv_mul_cancel₀ n, one_dilate] at m
  rw [m, dilate_dilate _ p l, mul_inv_cancel₀ n, one_dilate]

public section

theorem pairing_mul (x x' : S A) (y y' : S B) :
    pairing (S.mul x y) (S.mul x' y') =
      pairing x x' + pairing y y' + S.cross x y' + S.cross x' y := by
  unfold pairing
  rw [S.dist_mul_zero_sq, S.dist_mul_zero_sq, S.dist_mul_sq]
  ring

theorem cross_eq_pairing (x : S A) (y : S B) :
    S.cross x y = pairing (S.mul x 0) (S.mul 0 y) := by
  simp [pairing_mul]

section
variable [S.Cone]

theorem act_dilate (e : A.Iso B) (x : S A) (r : ℝ) :
    S.act e (dilate r x) = dilate r (S.act e x) :=
  S.map_dilate (fun x _ => S.act e x) (fun _ _ _ => by rw [S.act_interp, S.act_zero]) x x r

theorem sum_dilate (h : A.Same B) (x : S A) (y : S B) (r : ℝ) :
    S.sum h (dilate r x) (dilate r y) = dilate r (S.sum h x y) :=
  S.map_dilate _ (fun _ _ _ => by rw [S.sum_interp, S.sum_zero_zero]) x y r

theorem mul_dilate (x : S A) (y : S B) (r : ℝ) :
    S.mul (dilate r x) (dilate r y) = dilate r (S.mul x y) :=
  S.map_dilate _ (fun _ _ _ => by rw [S.mul_interp, S.mul_zero_zero]) x y r

theorem cross_dilate_left (x : S A) (y : S B) {r : ℝ} (hr : 0 ≤ r) :
    S.cross (dilate r x) y = r * S.cross x y := by
  rw [S.cross_eq_pairing, S.cross_eq_pairing, ← pairing_dilate _ _ hr,
    ← S.mul_dilate, dilate_zero]

theorem cross_dilate_right (x : S A) (y : S B) {r : ℝ} (hr : 0 ≤ r) :
    S.cross x (dilate r y) = r * S.cross x y := by
  rw [S.cross_comm, S.cross_dilate_left _ _ hr, S.cross_comm]

theorem mul_eq_coneAdd (x : S A) (y : S B) :
    S.mul x y = coneAdd (S.mul x 0) (S.mul 0 y) := by
  have p : (0 : ℝ) ≤ 1/2 := by norm_num
  have q : (1/2 : ℝ) ≤ 1 := by norm_num
  have h : interp x 0 (1/2) = interp 0 x (1/2) := by
    convert interp_one_sub x 0 (1/2) using 2
    norm_num
  rw [coneAdd, ← S.mul_interp, h, interp_zero_left _ p q, interp_zero_left _ p q, S.mul_dilate,
    dilate_dilate _ (by norm_num) p]
  norm_num

end

/-! ## Centered locus -/

theorem centered_iff (x : S A) : S.Centered x ↔ S.cross x x = 0 := by
  rw [Centered, S.dist_mul_zero_sq]
  constructor <;> intro h <;> linarith

@[simp] theorem centered_zero (A : Row C) : S.Centered (0 : S A) := by
  rw [centered_iff, cross_zero_left]

namespace Centered

variable {S} {x : S A} {y : S B}

theorem cross_left (hx : S.Centered x) (y : S B) : S.cross x y = 0 := by
  have h := S.cross_cauchy x y
  rw [(S.centered_iff x).mp hx, Real.sqrt_zero, zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

theorem cross_right (hy : S.Centered y) (x : S A) : S.cross x y = 0 := by
  rw [S.cross_comm, hy.cross_left]

theorem rk_eq (hx : S.Centered x) : rk x = 0 := by
  have h := S.rk_sq_le_cross x
  rw [hx.cross_left] at h
  nlinarith

theorem act (hx : S.Centered x) (e : A.Iso B) : S.Centered (S.act e x) := by
  rw [S.centered_iff, S.cross_act_left, hx.cross_left]

theorem sum (hx : S.Centered x) (hy : S.Centered y) (h : A.Same B) :
    S.Centered (S.sum h x y) := by
  rw [S.centered_iff]
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [S.cross_sum_left, hx.cross_left, hy.cross_left, mul_zero, mul_zero, mul_zero, add_zero]

theorem mul (hx : S.Centered x) (hy : S.Centered y) : S.Centered (S.mul x y) := by
  rw [S.centered_iff, S.cross_mul_left, hx.cross_left, hy.cross_left, add_zero]

theorem dilate [S.Cone] (hx : S.Centered x) (r : ℝ) : S.Centered (dilate r x) := by
  rw [← dilate_clamp, S.centered_iff, S.cross_dilate_left _ _ (le_max_right ..),
    hx.cross_left, mul_zero]

theorem interp (hx : S.Centered x) {x' : S A} (hx' : S.Centered x') (t : ℝ) :
    S.Centered (interp x x' t) := by
  rw [← interp_clamp, S.centered_iff, S.cross_interp_left _ _ _ (le_max_left ..)
    (max_le zero_le_one (min_le_right ..)), hx.cross_left, hx'.cross_left, mul_zero,
    mul_zero, add_zero]

theorem dist_mul_sq_left (hx : S.Centered x) {x' : S A} (hx' : S.Centered x') (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  simp [S.dist_mul_sq, hx.cross_left, hx'.cross_left]

theorem dist_mul_sq_right (hy : S.Centered y) {y' : S B} (hy' : S.Centered y') (x x' : S A) :
    dist (S.mul x y) (S.mul x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  simp [S.dist_mul_sq, hy.cross_right, hy'.cross_right]

end Centered

theorem isClosed_centered (A : Row C) : IsClosed {x : S A | S.Centered x} := by
  simp_rw [centered_iff]
  exact isClosed_eq ((S.continuous_cross ..).comp (continuous_id.prodMk continuous_id))
    continuous_const

theorem geoConvex_centered (A : Row C) : GeoConvex {x : S A | S.Centered x} :=
  fun _ hx _ hy _ _ _ => Centered.interp hx hy _

theorem Solar.cross_map {S T : LMS C} (R : S.Solar T) (x : S A) (y : S B) :
    T.cross (R x) (R y) = S.cross x y := by
  rw [T.cross_eq, S.cross_eq, ← R.map_mul, R.dist_zero, R.dist_zero, R.dist_zero]

theorem Solar.centered_iff {S T : LMS C} (R : S.Solar T) (x : S A) :
    T.Centered (R x) ↔ S.Centered x := by
  rw [T.centered_iff, S.centered_iff, R.cross_map]

theorem cross_eq_of_centered_shift (x : S A) (hx : S.Centered (shift x (-rk x))) (y : S B) :
    S.cross x y = rk x * rk y := by
  have g := hx.cross_left y
  rw [S.cross_shift_left] at g
  linear_combination g

variable [S.Pure]

theorem centered_iff_rk (x : S A) : S.Centered x ↔ rk x = 0 :=
  ⟨Centered.rk_eq, Pure.centered x⟩

theorem centered_shift (x : S A) : S.Centered (shift x (-rk x)) := by
  rw [S.centered_iff_rk, rk_shift, S.mass, one_mul, add_neg_cancel]

theorem cross_eq_of_pure (x : S A) (y : S B) : S.cross x y = rk x * rk y :=
  S.cross_eq_of_centered_shift x (S.centered_shift x) y

theorem dist_mul_sq_of_pure (x x' : S A) (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (rk x - rk x') * (rk y - rk y') := by
  simp only [S.dist_mul_sq, S.cross_eq_of_pure]
  ring

end
end OAI.NumberTheory.Langlands.LMS
