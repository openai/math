module

public import OAI.Probability.Langlands.Cov.TangentAPI
public import OAI.Probability.Langlands.Cov.Hot
public import OAI.Probability.Langlands.Cov.ResponseAPI
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Saturated ray gives the gradient at identity

Only directional derivatives needed.
-/

public section

namespace OAI.Probability.Langlands.Cov

open Filter
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem tower (x w : Herm ι) {d : ℝ} (hd : d < ⟪w,x⟫) :
    ∃ a : ℝ, 0 < a ∧ d < a * ‖w‖ ^ 2 - ‖w‖ * dist (a • w) x := by
  obtain ⟨a, ha⟩ := exists_gt (‖x‖^2 / (2 * (⟪w,x⟫ - d)))
  have p : 0 < 2 * (⟪w,x⟫ - d) := by linarith
  have pa : 0 < a := lt_of_le_of_lt (by positivity) ha
  rw [div_lt_iff₀ p] at ha
  refine ⟨a, pa, ?_⟩
  have e : dist (a • w) x ^ 2 = (a * ‖w‖)^2 - 2 * (a * ⟪w,x⟫) + ‖x‖^2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg pa.le,
      real_inner_smul_left]
  nlinarith [sq_nonneg (a * ‖w‖ - dist (a • w) x)]

theorem concave_ray {f : Point ι → ℝ}
    (hf : ∀ P Q, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (1-t) * f P + t * f Q ≤ f (line P Q t)) (x : Herm ι) :
    ConcaveOn ℝ Set.univ (fun t : ℝ => f (exp (-(t • x)))) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb e
  rw [show a = 1-b by linarith]
  have h := hf (ray 1 (-x) s) (ray 1 (-x) t) b ⟨hb, by linarith⟩
  rw [line_ray, show s + (t-s)*b = (1-b)*s + b*t by ring] at h
  simpa [ray] using h

theorem sat_deriv (ht : TangentLaw ι) {f : Point ι → ℝ} {w : Herm ι}
    (hf : ∀ x : Herm ι,
      ConcaveOn ℝ Set.univ (fun t : ℝ => f (exp (-(t • x)))))
    (hz : f 1 = 0) (hl : Lip ‖w‖ f)
    (hs : ∀ t : ℝ, 0 ≤ t → t * ‖w‖ ^ 2 ≤ f (exp (-(t • w))))
    (x : Herm ι) :
    HasDerivAt (fun t : ℝ => f (exp (-(t • x)))) ⟪w,x⟫ 0 := by
  let g (x : Herm ι) (t : ℝ) := f (exp (-(t • x)))
  have gz x : g x 0 = 0 := by simp [g,hz]
  have gn x t : g (-x) t = g x (-t) := by simp [g]
  have lower x d (hd : d < ⟪w,x⟫) : ∀ᶠ t in 𝓝[>] 0, d < g x t / t := by
    obtain ⟨a, ha, e⟩ := tower x w hd
    have T := ((ht (-(a • w)) (-x)).const_mul ‖w‖).const_sub (a * ‖w‖^2)
    rw [dist_neg_neg] at T
    filter_upwards [T.eventually (lt_mem_nhds e), self_mem_nhdsWithin]
      with t h (p : 0 < t)
    refine h.trans_le ?_
    rw [smul_neg, smul_neg, smul_smul, ← mul_div_assoc, sub_le_iff_le_add,
      ← add_div, le_div_iff₀ p]
    unfold g
    have hh := (abs_le.mp (hl (exp (-((t*a) • w))) (exp (-(t • x))))).1
    linarith [hs (t*a) (mul_pos p ha).le]
  have lim x : Tendsto (fun t => g x t / t) (𝓝[>] 0) (𝓝 ⟪w,x⟫) := by
    refine tendsto_order.2 ⟨lower x, ?_⟩
    intro d hd
    filter_upwards [lower (-x) (-d) (by simpa), self_mem_nhdsWithin] with t h (p : 0 < t)
    rw [gn, lt_div_iff₀ p] at h
    have c : ConcaveOn ℝ Set.univ (g x) := hf x
    have m := c.2 (Set.mem_univ t) (Set.mem_univ (-t))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp [gz] at m
    rw [div_lt_iff₀ p]
    linarith
  change HasDerivAt (g x) _ 0
  have e : slope (g x) 0 = fun t => g x t / t := by
    ext
    rw [slope_def_field, gz, sub_zero, sub_zero]
  rw [hasDerivAt_iff_tendsto_slope_left_right, e]
  refine ⟨?_, lim x⟩
  have n : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (0:ℝ))
      (continuous_neg.tendsto 0)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (p : t < 0)
    exact neg_pos.mpr p
  simpa [Function.comp_def, gn, div_neg] using ((lim (-x)).comp n).neg

end OAI.Probability.Langlands.Cov
