module

public import OAI.Probability.Langlands.Cov.Chart
import OAI.Probability.Langlands.CovarianceDiagonalization

/-!
# Log volume

This is the coordinate dual to the central temperature line (with
temperature sign reversed) in the positive definite symmetric space.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open scoped Matrix Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

/-- Real trace. -/
def Herm.tr (H : Herm ι) : ℝ := H.val.trace.re

variable [DecidableEq ι]

theorem Herm.inner_one (H : Herm ι) : inner ℝ H 1 = H.tr := by simp [inner_eq_trace, tr]

namespace Cov

/-- Half log determinant. -/
def logVol (P : Point ι) : ℝ := Real.log ‖P.val.det‖ / 2

theorem logVol_smul (P : Point ι) (F : Frame ι) :
    logVol (F • P) = Real.log ‖(F : Matrix ι ι ℂ).det‖ + logVol P := by
  have h1 := norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have h2 := norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit).ne_zero
  simp only [logVol, Point.val_smul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star]
  rw [Real.log_mul (mul_ne_zero h2 h1) h2, Real.log_mul h2 h1]
  ring

@[simp] theorem logVol_one : logVol (1 : Point ι) = 0 := by simp [logVol]

theorem logVol_diag (s : ι → ℝ) : logVol (diag s) = ∑ i, s i := by
  rw [logVol, val_diag, Matrix.det_diagonal, ← Complex.ofReal_prod,
    ← Real.exp_sum, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_exp, ← Finset.mul_sum]
  ring

theorem logVol_eq_trace (P : Point ι) : logVol P = (log P).tr := by
  obtain ⟨F,s,h,rfl⟩ := spectral P
  have e0 : Real.log ‖(F : Matrix ι ι ℂ).det‖ = 0 := by
    simpa [logVol_smul] using congrArg logVol h
  rw [logVol_smul, e0, zero_add, logVol_diag, Herm.tr, log_of_fix_one _ h, log_diag,
    Matrix.trace_mul_cycle, ← inv_of_fix_one h, ← Matrix.GeneralLinearGroup.coe_inv,
    Units.inv_mul, one_mul, Herm.val_diag]
  simp

@[simp]
theorem logVol_exp (H : Herm ι) : logVol (exp H) = H.tr := by simp [logVol_eq_trace]

theorem logVol_sub (P Q : Point ι) :
    logVol Q - logVol P = logVol (P.frame⁻¹ • Q) := by
  have h : logVol (P.frame⁻¹ • P) = 0 := by simp
  rw [logVol_smul] at h ⊢
  linarith

theorem logVol_line (P Q : Point ι) (t : ℝ) :
    logVol (line P Q t) = (1-t) * logVol P + t * logVol Q := by
  suffices logVol (line P Q t) - logVol P = t * (logVol Q - logVol P) by linarith
  rw [logVol_sub, logVol_sub, line, inv_smul_smul, logVol_eq_trace, log_pow, logVol_eq_trace]
  rw [← Herm.inner_one, ← Herm.inner_one, real_inner_smul_left]

theorem abs_logVol_sub_le (P Q : Point ι) :
    |logVol Q - logVol P| ≤ dist P Q * ‖(1 : Herm ι)‖ := by
  rw [logVol_sub, logVol_eq_trace, ← Herm.inner_one]
  exact abs_real_inner_le_norm ..

end Cov
end OAI.Probability.Langlands
