module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Distance retention under heating

Paper 4 `heat:transport`, metric argument. Here we streamline the
middle-half trick. At the midpoint, squared-distance comparison and
the energy inequality control a quad defect. Schematically, for
`z=heat(s,x), w=heat(t,y)`, vectors `t(z-x)` and `s(w-y)` must
nearly agree in formal squared norm. This also controls the distance
loss: Cauchy–Schwarz against `w-z`, in the needed orientation,
still holds (the squared norm on four points is nonnegative for
two positive and two negative coefficients). Thus when s,t are
comparable, up to midpoint Busemann gap, the new distance is not
only bounded by but near its Euclidean heat estimate.
-/

public section

namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X] [CAT0 X]

/-- Negative-type inequality with two points on each side. -/
private lemma four (x y z w : X) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : a + b = c + d) (hp : 0 < a + b) :
    0 ≤ a * c * dist x z ^ 2 + a * d * dist x w ^ 2 + b * c * dist y z ^ 2 + b * d * dist y w ^ 2 -
      a * b * dist x y ^ 2 - c * d * dist z w ^ 2 := by
  let n := a + b
  have hn : 0 < n := hp
  have hab : 1 - b / n = a / n := by field_simp; dsimp [n]; ring

  have hcd : 1 - d / n = c / n := by field_simp; dsimp [n]; linarith
  have h := (sq_nonneg _).trans (dist_interp_interp_sq_le x y z w
    (div_nonneg hb hn.le) ((div_le_one hn).mpr (by dsimp [n]; linarith))
    (div_nonneg hd hn.le) ((div_le_one hn).mpr (by dsimp [n]; linarith)))
  rw [hab, hcd] at h
  field_simp at h
  linarith

variable (ξ : Tits X) (o x y : X) {s t : ℝ}

/-- Cross defect. -/
private noncomputable def excess (ξ : Tits X) (x y : X) (s t : ℝ) :=
  let z := ξ.ray x s
  let w := ξ.ray y t
  dist x w ^ 2 - dist z w ^ 2 - s ^ 2 * dist ξ 0 ^ 2 + 2 * s * ξ.busemann z w

private lemma excess_nonneg (hs : 0 ≤ s) : 0 ≤ excess ξ x y s t := by
  have h := ξ.dist_ray_sq_le x (ξ.ray y t) hs
  rw [← ξ.busemann_add _ (ξ.ray x s), ξ.busemann_ray _ hs] at h
  dsimp only [excess]
  linear_combination h

/-- Quad defect on the two heat segments. -/
private noncomputable def bend (ξ : Tits X) (x y : X) (s t : ℝ) :=
  let z := ξ.ray x s
  let w := ξ.ray y t
  2 * s * t * dist ξ 0 ^ 2 + dist x y ^ 2 + dist z w ^ 2 - dist x w ^ 2 - dist y z ^ 2


private lemma cross_sq (hs : 0 < s) (ht : 0 < t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : 0 < u + v) :
    0 ≤ u ^ 2 * (s * t * bend ξ x y s t) + v ^ 2 * dist (ξ.ray x s) (ξ.ray y t) ^ 2 -
      v * u * (t * excess ξ x y s t + s * excess ξ y x t s) := by
  have pos : 0 < u * t + (u * s + v) := by
    obtain rfl | hu := hu.eq_or_lt
    · simpa using huv
    · positivity
  have h := four x (ξ.ray y t) y (ξ.ray x s) (by positivity) (by positivity)
    (show 0 ≤ u * s by positivity) (show 0 ≤ u * t + v by positivity) (by ring) pos
  rw [dist_comm x (ξ.ray x s), ξ.dist_ray_base _ hs.le, ξ.dist_ray_base _ ht.le,
    dist_comm (ξ.ray y t) (ξ.ray x s)] at h
  dsimp only [bend, excess]
  rw [dist_comm (ξ.ray y t) (ξ.ray x s), ξ.busemann_comm (ξ.ray y t)]
  linear_combination h


private lemma bend_bound (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bend ξ x y s t ≤ 4 * (s + t)*
      ((ξ.busemann o x + ξ.busemann o y) / 2 - ξ.busemann o (interp x y (1 / 2))) := by
  let z := ξ.ray x s
  let w := ξ.ray y t
  have h0 : (0:ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1:ℝ) / 2 ≤ 1 := by norm_num
  have cmp := dist_interp_interp_sq_le x y z w h0 h1 h0 h1
  rw [dist_comm x z, dist_comm y w, ξ.dist_ray_base _ hs, ξ.dist_ray_base _ ht] at cmp
  have eng := (sq_nonneg _).trans (ξ.dist_ray_sq_le (interp x y (1 / 2))
    (interp z w (1 / 2)) (show 0 ≤ (s + t) / 2 by positivity))
  rw [← ξ.busemann_sub o] at eng
  have cv := ξ.busemann_interp_le o z w h0 h1
  rw [ξ.busemann_ray' _ _ hs, ξ.busemann_ray' _ _ ht] at cv
  dsimp only [bend, z, w] at *
  linear_combination 4 * cmp + 4 * eng + 4 * (s + t) * cv

private lemma loss_eq (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist x y ^ 2 + 2 * (s - t) * ξ.busemann x y + (s - t) ^ 2 * dist ξ 0 ^ 2 =
      dist (ξ.ray x s) (ξ.ray y t) ^ 2 + bend ξ x y s t +
        excess ξ x y s t + excess ξ y x t s := by
  dsimp only [bend, excess]
  rw [dist_comm (ξ.ray y t), ξ.busemann_comm (ξ.ray y t),
    ← ξ.busemann_sub x (ξ.ray x s), ξ.busemann_ray' _ _ ht, ξ.busemann_ray _ hs]
  ring


private lemma retention_of_bend {r K : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ s) (ht : r ≤ t) (hs' : s ≤ 2 * r) (ht' : t ≤ 2 * r)
    (hk : 0 ≤ K) (bend_le : bend ξ x y s t ≤ K) :
    dist x y ^ 2 + 2 * (s - t) * ξ.busemann x y + (s - t) ^ 2 * dist ξ 0 ^ 2 ≤
      (dist (ξ.ray x s) (ξ.ray y t) + 2 * √K) ^ 2 := by
  obtain rfl | hr := hr.eq_or_lt
  · obtain rfl : s = 0 := by linarith
    obtain rfl : t = 0 := by linarith
    simp; gcongr; simp
  have hs0 := hr.trans_le hs
  have ht0 := hr.trans_le ht
  have scaled : s * t * bend ξ x y s t ≤ (2 * r * √K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk, pow_two]
    apply (mul_le_mul_of_nonneg_left bend_le (by positivity)).trans
    gcongr
  have cs : t * excess ξ x y s t + s * excess ξ y x t s ≤
      2 * (2 * r * √K) * dist (ξ.ray x s) (ξ.ray y t) := by
    apply CAT0.quadratic_bound (by positivity) dist_nonneg
    intro v hv hv'
    apply (cross_sq ξ x y hs0 ht0 (sub_nonneg.mpr hv') hv (by linarith)).trans
    gcongr
  have both : excess ξ x y s t + excess ξ y x t s ≤
      4 * √K * dist (ξ.ray x s) (ξ.ray y t) := by
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add]
    apply (add_le_add
      (mul_le_mul_of_nonneg_right ht (excess_nonneg _ _ _ hs0.le))
      (mul_le_mul_of_nonneg_right hs (excess_nonneg _ _ _ ht0.le))).trans
    exact cs.trans (le_of_eq (by ring))
  rw [loss_eq _ _ _ hs0.le ht0.le]
  linear_combination both + bend_le - 4 * Real.sq_sqrt hk + 3 * hk

/-- Reverse companion to `dist_ray_ray_sq_le` at comparable durations.
Any nonnegative upper bound K for four times the midpoint gap times the
sum of durations yields a metric error `2*√K`. -/
lemma retention {r K : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (ht : r ≤ t) (hs' : s ≤ 2 * r) (ht' : t ≤ 2 * r)
    (hk : 0 ≤ K)
    (gap : 4 * (s + t) * ((ξ.busemann o x + ξ.busemann o y) / 2 - ξ.busemann o (interp x y (1 / 2))) ≤ K) :
    dist x y ^ 2 + 2 * (s - t) * ξ.busemann x y + (s - t) ^ 2 * dist ξ 0 ^ 2 ≤
      (dist (ξ.ray x s) (ξ.ray y t) + 2 * √K) ^ 2 := by
  exact retention_of_bend ξ x y hr hs ht hs' ht' hk
    ((bend_bound ξ o x y (hr.trans hs) (hr.trans ht)).trans gap)

/-- Also get retention if energy when heating `y` is nearly the predicted one
as measured against `x`. -/
lemma retention_of_nominal {r K : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ s) (ht : r ≤ t) (hs' : s ≤ 2 * r) (ht' : t ≤ 2 * r) (hk : 0 ≤ K)
    (near : dist x y ^ 2 + 2 * t * ξ.busemann y x + t ^ 2 * dist ξ 0 ^ 2 ≤
      dist x (ξ.ray y t) ^ 2 + K) :
    dist x y ^ 2 + 2 * (s - t) * ξ.busemann x y + (s - t) ^ 2 * dist ξ 0 ^ 2 ≤
      (dist (ξ.ray x s) (ξ.ray y t) + 2 * √K) ^ 2 := by
  apply retention_of_bend ξ x y hr hs ht hs' ht' hk
  have far := ξ.dist_ray_sq_le y (ξ.ray x s) (hr.trans ht)
  rw [dist_comm, ξ.busemann_ray' _ _ (hr.trans hs)] at far
  unfold bend
  linear_combination far + near

end OAI.NumberTheory.Langlands.Tits
