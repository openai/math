module

public import OAI.NumberTheory.Langlands.GaussianDefs
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Gaussian clipped covariance bound by linear regression. -/

namespace OAI.NumberTheory.Langlands.GaussianPair

open ProbabilityTheory _root_.MeasureTheory

variable {μ : Measure (ℝ × ℝ)} {v w c : ℝ}

private theorem strip {d : ℝ → ℝ} (h : Monotone d) (k : LipschitzWith 1 d) (x : ℝ) :
    0 ≤ (d x - d 0)*x ∧ (d x - d 0)*x ≤ x^2 := by
  constructor
  · rcases le_total 0 x with h0 | h0
    · exact mul_nonneg (sub_nonneg.mpr (h h0)) h0
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h h0)) h0
  · have hx : |d x - d 0| ≤ |x| := by simpa [Real.dist_eq] using k.dist_le_mul x 0
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Using a monotone 1-Lipschitz speed never costs more negative
covariance than two straight readings. -/
public theorem min_cross_le (h : GaussianPair μ v w c)
    (d : ℝ → ℝ) (hd : Monotone d) (lip : LipschitzWith 1 d) :
    min 0 c ≤ ∫ p, d p.1 * p.2 ∂μ := by
  have := h.gaussian
  have hG : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : MemLp X 2 μ := (hG.map A).memLp_two
  have hy : MemLp Y 2 μ := (hG.map B).memLp_two
  by_cases hv : v = 0
  · have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hx.integrable_sq).mp
      (h.sq_fst.trans hv)
    apply (min_le_left ..).trans
    apply le_of_eq
    calc
      0 = ∫ p, d 0 * p.2 ∂μ := by rw [integral_const_mul, h.mean_snd, mul_zero]
      _ = ∫ p, d p.1 * p.2 ∂μ := by
        refine integral_congr_ae (ae.mono ?_)
        intro p (hp : p.1^2 = 0)
        simp only [sq_eq_zero_iff.mp hp]
  let k := c / v
  have slope : k * v = c := div_mul_cancel₀ _ hv
  let Z := Y - fun p => k * X p
  have hz : HasGaussianLaw (fun p => (X p, Z p)) μ := hG.map (A.prod (B - k • A))
  have cov {F : ℝ × ℝ → ℝ} (hf : MemLp F 2 μ) :
      cov[F, X; μ] = ∫ p, F p * X p ∂μ := by
    rw [covariance_eq_sub hf hx, show (∫ p, X p ∂μ) = 0 from h.mean_fst, mul_zero, sub_zero]
    rfl
  have cov' {F : ℝ × ℝ → ℝ} (hf : MemLp F 2 μ) :
      cov[F, Z; μ] = (∫ p, F p * Y p ∂μ) - k * ∫ p, F p * X p ∂μ := by
    rw [covariance_sub_right hf hy (hx.const_mul k), covariance_const_mul_right, cov hf,
      covariance_eq_sub hf hy, show (∫ p, Y p ∂μ) = 0 from h.mean_snd, mul_zero, sub_zero]
    rfl
  have free : X ⟂ᵢ[μ] Z := hz.indepFun_of_covariance_eq_zero (by
    rw [cov' hx]
    simp [X, Y, h.cross, ← sq, h.sq_fst, slope])
  let g t := d t - d 0
  have gl : LipschitzWith 1 g := by
    intro a b
    simpa [g, sub_eq_add_neg] using lip a b
  let F := g ∘ X
  have hf : MemLp F 2 μ := gl.comp_memLp (sub_self _) hx
  have ci : cov[F, Z; μ] = 0 :=
    (free.comp gl.continuous.measurable measurable_id).covariance_eq_zero hf hz.snd.memLp_two
  rw [cov' hf, sub_eq_zero] at ci
  have step (p) : 0 ≤ F p * X p ∧ F p * X p ≤ X p ^ 2 := strip hd lip _
  calc
    _ ≤ k * ∫ p, F p * X p ∂μ := by
      rcases le_total 0 k with h0 | h0
      · exact min_le_of_left_le (mul_nonneg h0 (integral_nonneg (fun p => (step p).1)))
      · rw [← slope]
        apply min_le_of_right_le
        exact mul_le_mul_of_nonpos_left ((integral_mono (hf.integrable_mul hx)
          hx.integrable_sq (fun p => (step p).2)).trans_eq h.sq_fst) h0
    _ = ∫ p, F p * Y p ∂μ := ci.symm
    _ = ∫ p, F p * Y p + d 0 * Y p ∂μ := by
      rw [integral_add _ ((hy.integrable (by norm_num)).const_mul _),
        integral_const_mul, show (∫ p, Y p ∂μ) = 0 from h.mean_snd, mul_zero, add_zero]
      exact hf.integrable_mul hy
    _ = _ := by simp [F, X, Y, g, sub_mul]

end OAI.NumberTheory.Langlands.GaussianPair
