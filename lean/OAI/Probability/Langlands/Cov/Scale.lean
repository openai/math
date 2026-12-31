module

public import OAI.Probability.Langlands.CovarianceDiagonalization
public import OAI.Probability.Langlands.Cov.Dual
public import OAI.Probability.Langlands.CovarianceLogVolume

/-!
# Uniform scaling and longitude
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder

variable {ι κ : Type*}
variable (s t : ℝ) (P Q : Point ι)

/-- Increase all log standard deviations by `t`. -/
def scale (t : ℝ) (Q : Point ι) : Point ι :=
  ⟨Real.exp (2*t) • Q.val, Q.posDef.smul (Real.exp_pos _)⟩

@[simp] theorem val_scale : (scale t Q).val = Real.exp (2*t) • Q.val := rfl

@[simp] theorem scale_zero : scale 0 Q = Q := Point.ext (by simp)

theorem scale_add : scale (s+t) Q = scale s (scale t Q) :=
  Point.ext (by simp [mul_add, Real.exp_add, mul_smul])

@[simp]
theorem scale_neg_scale : scale (-t) (scale t Q) = Q := by rw [← scale_add]; simp

theorem scale_sub (i : κ ↪ ι) : scale t (Q.sub i) = (scale t Q).sub i :=
  Point.ext rfl

variable [Fintype ι]

theorem scale_prod [Fintype κ] (R : Point κ) :
    scale t (P.prod R) = (scale t P).prod (scale t R) :=
  Point.ext (by simp [Matrix.fromBlocks_smul])

variable [DecidableEq ι]

theorem scale_smul (F : Frame ι) : scale t (F • Q) = F • scale t Q :=
  Point.ext (by simp)

omit [Fintype ι] in
theorem scale_diag (x : ι → ℝ) :
    scale t (diag x) = diag (fun i ↦ t + x i) := Point.ext <| by
  ext i j
  by_cases i = j <;> simp [*, mul_add, Real.exp_add, Complex.real_smul]

omit [Fintype ι] in
theorem scale_one : scale t (1 : Point ι) = diag (fun _ ↦ t) := by
  rw [← diag_zero, scale_diag]
  simp

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius in
theorem exp_add_one (H : Herm ι) :
    exp (H + t • 1) = scale t (exp H) := by
  have he : exp (t • 1 : Herm ι) = scale t 1 := by
    rw [scale_one, ← exp_diag]
    congr 1
    ext i j
    by_cases i = j <;> simp [*, Complex.real_smul]
  apply Point.ext
  rw [val_exp, Herm.val_add, smul_add]
  refine (NormedSpace.exp_add_of_commute ?_).trans ?_
  · rw [Herm.val_smul, Herm.val_one]
    exact ((Commute.one_right _).smul_right t).smul_right _
  · change (exp H).val * (exp (t • 1 : Herm ι)).val = _
    rw [he]
    simp

@[simp] theorem log_scale : log (scale t Q) = log Q + t • 1 := by
  rw [← exp_log Q, ← exp_add_one, log_exp, log_exp]

theorem inv_scale : (scale t Q)⁻¹ = scale (-t) Q⁻¹ := by
  apply log_injective
  rw [log_inv, log_scale, log_scale, log_inv, neg_smul]
  abel

@[simp] theorem logVol_scale :
    logVol (scale t Q) = logVol Q + t * Fintype.card ι := by
  rw [logVol_eq_trace, log_scale, logVol_eq_trace]
  simp [Herm.tr]

@[simp] theorem logVol_inv : logVol Q⁻¹ = -logVol Q := by
  rw [logVol_eq_trace, log_inv, logVol_eq_trace]
  simp [Herm.tr]

theorem norm_one_sq : ‖(1 : Herm ι)‖ ^ 2 = Fintype.card ι := by
  rw [← real_inner_self_eq_norm_sq, Herm.inner_one]
  simp [Herm.tr]

theorem dist_scale_sq :
    dist P (scale t Q) ^ 2 =
      dist P Q ^ 2 + 2*t*(logVol Q - logVol P) + t^2 * Fintype.card ι := by
  rw [dist_eq, ← scale_smul, log_scale, norm_add_sq_real, real_inner_smul_right,
    Herm.inner_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_one_sq,
    logVol_sub, logVol_eq_trace, dist_eq]
  ring

theorem pow_scale : pow (scale t Q) s = scale (s*t) (pow Q s) := by
  apply log_injective
  simp [smul_add, smul_smul]

theorem line_scale_right : line P (scale t Q) s = scale (s*t) (line P Q s) := by
  rw [line, ← scale_smul, pow_scale, ← scale_smul, line]

theorem line_scale_left : line (scale t P) Q s = scale ((1-s)*t) (line P Q s) := by
  rw [line_reverse, line_scale_right, ← line_reverse]

theorem line_scale (r : ℝ) :
    line (scale s P) (scale t Q) r = scale ((1-r)*s+r*t) (line P Q r) := by
  rw [line_scale_left, line_scale_right, scale_add]

@[simp]
theorem dist_scale : dist (scale t P) (scale t Q) = dist P Q := by
  apply (sq_eq_sq₀ (Point.dist_nonneg ..) (Point.dist_nonneg ..)).mp
  rw [dist_scale_sq, Point.dist_comm, dist_scale_sq, logVol_scale, Point.dist_comm Q]
  ring

end OAI.Probability.Langlands.Cov
