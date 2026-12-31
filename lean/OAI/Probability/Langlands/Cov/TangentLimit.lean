module

public import OAI.Probability.Langlands.Cov.Smooth

/-! # The covariance chart identifies the tangent metric -/

public section

namespace OAI.Probability.Langlands.Cov

open Filter Topology
open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasDerivAt_tail_log_exp (H G : Herm ι) :
    HasDerivAt (fun t : ℝ => log ((exp (t • H)).frame⁻¹ • exp (t • G))) (G-H) 0 := by
  let f (v : Herm ι × Herm ι) := log ((exp v.1).frame⁻¹ • exp v.2)
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_tail_log (contDiffAt_exp contDiffAt_fst) (contDiffAt_exp contDiffAt_snd)
  let L := fderiv ℝ f 0
  have h (v) : HasDerivAt (fun t : ℝ => f (t • v)) (L v) 0 := by
    have hh : HasFDerivAt f L ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (hf.differentiableAt one_ne_zero).hasFDerivAt
    apply hh.comp_hasDerivAt (f := fun t => t • v)
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have h₀ : L (H,H) = 0 := by
    apply (h (H,H)).unique
    simpa [f] using hasDerivAt_const (0 : ℝ) (0 : Herm ι)
  have h₁ (A) : L (0,A) = A := by
    apply (h (0,A)).unique
    simpa [f] using (hasDerivAt_id' (0 : ℝ)).smul_const A
  have : L (H,G) = G-H := by
    rw [show (H,G) = (H,H) + (0,G-H) by ext <;> simp, map_add, h₀, h₁, zero_add]
  exact this ▸ h (H,G)

theorem tendsto_dist_exp_div (H G : Herm ι) :
    Tendsto (fun t : ℝ => dist (exp (t • H)) (exp (t • G)) / t)
      (𝓝[>] 0) (𝓝 (dist H G)) := by
  rw [dist_comm H, dist_eq_norm_sub]
  apply (hasDerivAt_tail_log_exp H G).tendsto_slope_zero_right.norm.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [norm_smul, Cov.dist_eq, div_eq_inv_mul, abs_of_pos ht]

end OAI.Probability.Langlands.Cov
