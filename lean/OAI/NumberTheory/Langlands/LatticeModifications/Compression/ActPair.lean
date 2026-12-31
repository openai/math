module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActLength
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.Tits.HeatRetention
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.Tactic.LinearCombination

/-!
# Two-duration estimate

Paper 4 `heat:transport`. To compare x and y with different durations,
heat both in direction catalyst minus noise minus total, for half
their durations plus a common long time. Now auxiliary factors split
off at the same temperatures. By `retention`, midpoint activation
controls the metric loss relative to a nominal squared distance.
Translating back, use the extracted message length estimate to
cancel all corrections except that for the noise temperature difference.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {K : LabelKit} {H : Geo K} {M : Lab K}

lemma deficit_interp {A N : Lab K} (S T : ℝ) (x y : State H ((A.prod N).prod M)) {r : ℝ}
    (h : 0 ≤ r) (h' : r ≤ 1) :
    (1 - r) * deficit S x + r * deficit T y ≤ deficit ((1 - r) * S + r * T) (interp x y r) := by
  unfold deficit
  linear_combination (joint ..).busemann_interp_le 0 x y h h'

private def towards (H : Geo K) (A N M : Lab K) :=
  (chamber H A N M).dir ((0, -2), -1)


namespace Ready

variable {C L : Lab K}

private lemma towards_shift : DirShift (joint H C L M) (towards H C L M) (-1) := by
  rw [chamber_joint, towards, show ((0, -2), -1) = (((1, -1), 0) : (ℝ × ℝ) × ℝ) +
    ((-1, -1), -1) by ext <;> norm_num]
  exact chamber_shift ..

private lemma towards_cost (S : ℝ) (x : State H ((C.prod L).prod M)) :
    (towards H C L M).busemann 0 x = S * rate H L + lon x - deficit S x := by
  rw [towards_shift.busemann, deficit]
  ring

private lemma towards_speed : dist (towards H C L M) 0 ^ 2 = 4 * rate H L + rate H M := by
  rw [towards, HeatPlane.speed_sq, chamber_dot]; dsimp; ring

variable {A N : ALab K} {S T U : ℝ} {x y : State H ((A.lab.prod N.lab).prod M)} [Split H]

private lemma towards_split (hx : Ready A N S x) (hs : S ≤ U)
    {δ : ℝ} (hc : deficit S x ≤ 2 * δ) :
    dist ((towards ..).ray x (U + S / 2)) ((0 ⊗ₑ anchor H N.lab (-(2 * U))) ⊗ₑ
      warm (extract S x) (-(U + S / 2))) ≤ 6 * √(U * δ) := by
  have hs0 := hx.nonneg
  have hu := hs0.trans hs
  have c := hx.deficit_nonneg
  have hd : 0 ≤ δ := by linarith
  have k := hx.split_continued (show S ≤ U + S / 2 by linarith)
  rw [← dist_warm _ _ (-(U + S / 2)), result, warm_tens, warm_tens, warm_anchor, warm_anchor,
    add_neg_cancel, anchor_zero, show S - _ + _ = -(2 * U) by ring] at k
  rw [towards_shift.ray _ (by positivity), mul_neg_one]
  apply k.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul hs hc c hu]


private lemma compare {q d w z g R r : ℝ} (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (wr : w ≤ d + r)
    (lo : z ^ 2 ≤ R) (hi : R ≤ (z + 8 * q) ^ 2)
    (zw : |z - w| ≤ 12 * q) (gg : |R - w ^ 2 - g| ≤ 12 * q ^ 2) :
    |g| ≤ 1000 * (q ^ 2 + q * (d + r)) := by
  rw [abs_le] at zw gg ⊢
  have hz' : z ≤ w + 12 * q := by linarith
  have hw' : w ≤ z + 12 * q := by linarith
  have zsq := pow_le_pow_left₀ hz hz' 2
  have wsq := pow_le_pow_left₀ hw hw' 2
  have a := mul_le_mul_of_nonneg_left hz' hq
  have b := mul_le_mul_of_nonneg_left wr hq
  constructor <;> linarith [sq_nonneg q, mul_nonneg hq hw]

lemma pair (hx : Ready A N S x) (hy : Ready A N T y) (hs : S ≤ U) (ht : T ≤ U) :
    let D := deficit ((S + T) / 2) (interp x y (1 / 2))
    let d := dist (extract S x) (extract T y)
    |dist x y ^ 2 - (T - S) ^ 2 * rate H N.lab - d ^ 2| ≤
      1000 * (U * D + √(U * D) * (d + U * √(rate H M))) := by
  intro D d
  have S0 := hx.nonneg
  have T0 := hy.nonneg
  have u := S0.trans hs
  have x0 := hx.deficit_nonneg
  have y0 := hy.deficit_nonneg
  have conc := deficit_interp S T x y (show 0 ≤ 1 / 2 by norm_num) (by norm_num)
  rw [show _ + 1 / 2 * T = (S + T) / 2 by ring] at conc
  have cx : deficit S x ≤ 2 * D := by unfold D; linarith
  have cy : deficit T y ≤ 2 * D := by unfold D; linarith
  have D0 : 0 ≤ D := by linarith
  let s := U + S / 2
  let t := U + T / 2
  have s1 : U ≤ s := by unfold s; linarith only [S0, T0, u, hs, ht]
  have s2 : s ≤ 2 * U := by unfold s; linarith only [S0, T0, u, hs, ht]
  have t1 : U ≤ t := by unfold t; linarith only [S0, T0, u, hs, ht]
  have t2 : t ≤ 2 * U := by unfold t; linarith only [S0, T0, u, hs, ht]
  let ξ := towards H A.lab N.lab M
  have lo := ξ.dist_ray_ray_sq_le x y (u.trans s1) (u.trans t1)
  let m := interp x y (1 / 2)
  have hm : lon m = (lon x + lon y) / 2 := by
    unfold m; rw [lon_interp _ _ (by norm_num) (by norm_num)]; ring
  have g : (ξ.busemann 0 x + ξ.busemann 0 y) / 2 - ξ.busemann 0 m ≤ D := by
    rw [towards_cost S x, towards_cost T y, towards_cost ((S + T) / 2) m, hm]
    change _ - (_ + _ - D) ≤ D
    linarith only [x0, y0]
  have hi := ξ.retention 0 x y u s1 t1 s2 t2 (K := 16 * (U * D)) (by positivity)
    ((mul_le_mul_of_nonneg_left g (show 0 ≤ 4 * (s + t) by linarith only [u, s1, t1])).trans (by
      linarith only [mul_le_mul_of_nonneg_right (add_le_add s2 t2) D0]))
  have four : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), four, ← mul_assoc,
    show (2 : ℝ) * 4 = 8 by norm_num] at hi

  let w := dist (warm (extract S x) (-s)) (warm (extract T y) (-t))
  have e : |dist (ξ.ray x s) (ξ.ray y t) - w| ≤ 12 * √(U * D) := by
    have := (dist_dist_dist_le ..).trans (add_le_add (hx.towards_split hs cx)
      (hy.towards_split ht cy))
    rw [dist_tens_tens_left] at this
    exact this.trans (le_of_eq (by ring))
  conv_rhs => rhs; lhs; rw [← Real.sq_sqrt (show 0 ≤ U * D by positivity)]
  refine compare (by positivity) dist_nonneg dist_nonneg ?_ lo hi e ?_
  · rw [dist_warm_warm, dist_comm]
    apply (dist_triangle _ (extract S x) _).trans
    rw [dist_comm _ (extract S x)]
    apply add_le_add le_rfl
    apply le_of_sq_le_sq _ (by positivity)
    rw [dist_comm, dist_warm_self_sq, mul_pow, Real.sq_sqrt (rate_nonneg ..)]
    apply mul_le_mul_of_nonneg_right _ (rate_nonneg ..)
    exact sq_le_sq' (by linarith only [s1, t2, s2, t1]) (by linarith only [s1, t2, s2, t1])
  · rw [dist_warm_warm, dist_warm_sq, ← ξ.busemann_sub 0, towards_cost S x, towards_cost T y,
      towards_speed, Real.sq_sqrt (by positivity)]
    have hb : |T - S| ≤ U := by rw [abs_le]; constructor <;> linarith only [hs, ht, S0, T0]
    have he : |(T - S) * rate H N.lab + (deficit T y - deficit S x) - (lon y - lon x) +
        (lon (extract T y) - lon (extract S x))| ≤ 12 * D := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hx.length, abs_le.mp hy.length, x0, y0, cx, cy]
    have hg := mul_le_mul hb he (abs_nonneg _) u
    rw [← abs_mul] at hg
    refine LE.le.trans (le_of_eq ?_) (hg.trans (le_of_eq ?_))
    · congr 1; rw [show -s - -t = (T - S) / 2 by dsimp [s, t]; ring,
        show s - t = (S - T) / 2 by dsimp [s, t]; ring]; unfold d; ring
    · ring

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
