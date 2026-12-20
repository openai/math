module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Absorbing constants in the determinant estimates

Here `U` will bound a number of geometric constants for a fixed abelian
variety, including comparison factors between dimension and intersection
degree. We must take some care not to lose e.g. a mixed factor of the
section height and log-degree.
-/

public section
namespace SAV.Volume

open Real

/-- Total height estimate. `N` counts points and `D` bounds the determinant
size. `H` is the section budget, `r` the interpolation multiple, `E` the
global probe error, `t` the log-degree. -/
lemma total_arith {U N D H r E l t : ℝ}
    (hu : 1 ≤ U) (hn : 0 ≤ N) (hd : 0 ≤ D) (hd' : D ≤ U * N)
    (hh : 1 ≤ H) (hr : 1 + r ≤ U) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hlog : log D ≤ U * (1 + t)) (he : E ≤ log D + l * U) :
    D * (log D + (H + r * H + E)) + N * E ≤
      N * (1000 * U^2 * (H + l + t)) := by
  have u0 : 0 ≤ U := zero_le_one.trans hu
  have h0 : 0 ≤ H := zero_le_one.trans hh
  let W := H + l + t
  let B := U * W
  have w0 : 0 ≤ W := by unfold W; positivity
  have b0 : 0 ≤ B := by unfold B; positivity
  have e : E ≤ B := by
    unfold B W
    linarith only [he, hlog, mul_le_mul_of_nonneg_left hh u0]
  have m : H + r * H ≤ B := by
    rw [← one_add_mul]
    exact mul_le_mul hr (by unfold W; linarith) h0 u0
  have o : log D ≤ B := hlog.trans
    (mul_le_mul_of_nonneg_left (by unfold W; linarith) u0)
  calc
    _ ≤ D * (3 * B) + N * B := add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [o, m, e]) hd)
      (mul_le_mul_of_nonneg_left e hn)
    _ ≤ U * N * (3 * B) + U * N * B := add_le_add
      (mul_le_mul_of_nonneg_right hd' (by positivity))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn hu) b0)
    _ = N * (4 * U^2 * W) := by unfold B; ring
    _ ≤ N * (1000 * U^2 * W) := by gcongr; norm_num

private lemma sq_estimate (a b : ℝ) : (a+b)^2 ≤ 2 * (a^2 + b^2) := by
  linarith only [sq_nonneg (a-b)]

/-- Cost estimate at a single point. `j` and `k` are the new and old
log degrees over ℚ; `a` the old adelic cost. The `y` term is degree
times height of the point. -/
lemma cost_arith {U H r y j k a t : ℝ}
    (hu : 1 ≤ U) (hh : 1 ≤ H) (hr : 1 + r ≤ U) (hy : 0 ≤ y)
    (hj : 0 ≤ j) (ha : 100 * (1 + k)^2 ≤ a)
    (hjk : j ≤ U * (1 + t) + k) :
    100 * (1 + j)^2 + 2 * (r * H + r * y + (a + 1) + j) ≤
      1000 * U^2 * (a + H + y + t^2) := by
  have u0 : U ≤ U^2 := le_self_pow₀ hu (by decide)
  have h0 : 0 ≤ H := zero_le_one.trans hh
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  let W := a + H + y + t^2
  let B := U^2 * W
  have w0 : 0 ≤ W := by unfold W; positivity
  have wb : W ≤ B := le_mul_of_one_le_left w0 (hu.trans u0)
  have e : r * H + r * y ≤ B := by
    rw [← mul_add]
    exact mul_le_mul ((by linarith : r ≤ U).trans u0)
      (by unfold W; linarith [sq_nonneg t]) (by positivity) (sq_nonneg _)
  have c : a + 1 ≤ B := le_trans (by unfold W; linarith [sq_nonneg t]) wb
  have q := calc
    (1 + j)^2 ≤ (U * (1 + t) + (1 + k))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hjk]) _
    _ ≤ 2 * ((U * (1 + t))^2 + (1 + k)^2) := sq_estimate ..
    _ ≤ 2 * (U^2 * (2 * W) + B) := by
      rw [mul_pow]
      gcongr
      · unfold W
        linarith [sq_estimate 1 t]
      · linarith
    _ = 6 * B := by unfold B; ring
  rw [mul_assoc 1000]
  change _ ≤ 1000 * B
  linarith only [q, e, c, hj, sq_nonneg j]

end SAV.Volume
