module

public import OAI.Probability.Langlands.Cov.Chart
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Changing frames

Covariance powering after whitening is independent of whitening frame.
Consequently lines and distance are invariant under the group. We also
characterize midpoints by the matrix geometric mean equation.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (P Q : Point ι)

@[simp] theorem log_pow (t : ℝ) : log (pow P t) = t • log P := log_exp _

@[simp] theorem pow_zero : pow P 0 = 1 := by simp [pow]

@[simp] theorem pow_one : pow P 1 = P := by simp [pow]

@[simp] theorem one_pow (t : ℝ) : pow (1 : Point ι) t = 1 := by simp [pow]

@[simp] theorem pow_pow (s t : ℝ) : pow (pow P s) t = pow P (s*t) := by
  simp [pow, smul_smul, mul_comm]

@[simp] theorem root_one : root (1 : Point ι) = 1 := one_pow _

theorem pow_add (s t : ℝ) :
    (pow P (s+t)).val = (pow P s).val * (pow P t).val := by
  simp only [pow, val_exp, Herm.val_smul, Herm.val_add, add_smul, smul_add]
  exact NormedSpace.exp_add_of_commute ((((Commute.refl (log P).val).smul_left s).smul_right t).smul_left
    (2 : ℝ) |>.smul_right (2 : ℝ))

@[simp]
theorem root_mul_root : (root P).val * (root P).val = P.val := by
  rw [root, ← pow_add, add_halves, pow_one]

theorem eq_root_iff : P = root Q ↔ P.val * P.val = Q.val := by
  refine ⟨fun h ↦ by rw [h, root_mul_root], fun h ↦ ?_⟩
  have : Q = pow P (1+1) := Point.ext <| by rw [pow_add, pow_one, h]
  rw [this, root, pow_pow]
  norm_num

@[simp]
theorem Point.coe_frame : (P.frame : Matrix ι ι ℂ) = (root P).val := rfl

@[simp]
theorem Point.frame_smul_one : P.frame • (1 : Point ι) = P := Point.ext <| by simp

@[simp]
theorem Point.frame_one : (1 : Point ι).frame = 1 := Units.ext (by simp)

@[simp]
theorem Point.inv_frame_smul : P.frame⁻¹ • P = (1 : Point ι) :=
  inv_smul_eq_iff.mpr (P.frame_smul_one.symm)

theorem log_injective : Function.Injective (log (ι := ι)) := fun _ _ h ↦ by
  simpa using congrArg exp h

section Unitary

variable {U : Frame ι} (h : U • (1 : Point ι) = (1 : Point ι))
include h
local notation "u" => (U : Matrix ι ι ℂ)

theorem inv_of_fix_one : u⁻¹ = uᴴ :=
  Matrix.inv_eq_right_inv (by simpa using congrArg Point.val h)

theorem log_of_fix_one : (log (U • P)).val = u * (log P).val * uᴴ := by
  let H := Herm.mk (u * (log P).val * uᴴ)
    (by simp [Matrix.IsHermitian, Matrix.mul_assoc])
  have : U • P = exp H := by
    apply Point.ext
    erw [val_exp, Herm.val_mk, Point.val_smul, ← inv_of_fix_one h]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ U.isUnit,
      ← val_exp, exp_log]
  rw [this, log_exp]
  rfl

theorem pow_of_fix_one (s : ℝ) : pow (U • P) s = U • pow P s := by
  apply log_injective
  apply Herm.ext
  simp [log_of_fix_one _ h]

theorem norm_log_of_fix_one : ‖log (U • P)‖ = ‖log P‖ := by
  have hu : uᴴ * u = 1 := by
    rw [← inv_of_fix_one h, ← Matrix.GeneralLinearGroup.coe_inv]
    exact Units.inv_mul _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Herm.inner_eq_trace, Herm.inner_eq_trace, log_of_fix_one _ h]
  have cancel (X) : uᴴ * (u * X) = X := by rw [← Matrix.mul_assoc, hu, one_mul]
  rw [← Matrix.mul_assoc _ _ uᴴ, Matrix.trace_mul_comm _ uᴴ]
  simp [Matrix.mul_assoc, cancel]

end Unitary

@[simp]
theorem one_line (s : ℝ) : line 1 P s = pow P s := by simp [line]

@[simp]
theorem dist_one : dist (1 : Point ι) P = ‖log P‖ := by simp [dist_eq]

variable (G : Frame ι)

@[simp]
theorem line_smul (s : ℝ) : line (G • P) (G • Q) s = G • line P Q s := by
  let U := (G • P).frame⁻¹ * G * P.frame
  have h : U • (1 : Point ι) = (1 : Point ι) := by simp [U, mul_smul]
  unfold line
  have : (G • P).frame⁻¹ • (G • Q) = U • (P.frame⁻¹ • Q) := by simp [U, mul_smul]
  rw [this, pow_of_fix_one _ h]
  simp [U, mul_smul]

@[simp]
theorem mid_smul : mid (G • P) (G • Q) = G • mid P Q := line_smul ..

@[simp]
theorem dist_smul : dist (G • P) (G • Q) = dist P Q := by
  let U := (G • P).frame⁻¹ * G * P.frame
  have h : U • (1 : Point ι) = (1 : Point ι) := by simp [U, mul_smul]
  have : (G • P).frame⁻¹ • (G • Q) = U • (P.frame⁻¹ • Q) := by simp [U, mul_smul]
  rw [dist_eq, dist_eq, this, norm_log_of_fix_one _ h]

theorem eq_mid_iff (X : Point ι) :
    X = mid P Q ↔ X.val * P.val⁻¹ * X.val = Q.val := by
  let A := ((P.frame⁻¹ : Frame ι) : Matrix ι ι ℂ)
  have hA : Aᴴ = A := by simp [A, Matrix.conjTranspose_nonsing_inv]
  have hU : IsUnit A := P.frame⁻¹.isUnit
  have hP : P.val⁻¹ = A * A := by
    simp [A, ← Matrix.mul_inv_rev]
  change X = P.frame • root _ ↔ _
  rw [← inv_smul_eq_iff, eq_root_iff, Point.val_smul, Point.val_smul, hA, hP]
  simpa only [Matrix.mul_assoc] using
    ((hU.mul_left_inj.trans hU.mul_right_inj) :
      A * (X.val * (A*A) * X.val) * A = A * Q.val * A ↔ _)

theorem frame_pow_smul_pow (s t : ℝ) :
    (pow P s).frame • pow P t = pow P (s+t) := by
  apply Point.ext
  simp only [Point.val_smul, Point.coe_frame, Point.conjTranspose_val,
    root, pow_pow, ← pow_add]
  rw [show s * (1 / 2) + t + s * (1 / 2) = s + t by ring]

theorem inv_frame_pow_smul_pow (s t : ℝ) :
    (pow P s).frame⁻¹ • pow P t = pow P (t-s) := by
  rw [inv_smul_eq_iff, frame_pow_smul_pow, add_sub_cancel]

theorem line_pow (s t r : ℝ) :
    line (pow P s) (pow P t) r = pow P (s + (t-s)*r) := by
  rw [line, inv_frame_pow_smul_pow, pow_pow, frame_pow_smul_pow]

theorem dist_pow (s t : ℝ) :
    dist (pow P s) (pow P t) = |s - t| * ‖log P‖ := by
  rw [dist_eq, inv_frame_pow_smul_pow, log_pow, norm_smul, Real.norm_eq_abs, abs_sub_comm]

theorem line_line (s t r : ℝ) :
    line (line P Q s) (line P Q t) r = line P Q (s + (t-s)*r) := by
  change line (P.frame • _) (P.frame • _) _ = _
  rw [line_smul, line_pow]
  rfl

theorem dist_line (s t : ℝ) :
    dist (line P Q s) (line P Q t) = |s-t| * dist P Q := by
  rw [line, line, dist_smul, dist_pow, dist_eq]

@[simp] theorem line_zero : line P Q 0 = P := by simp [line]

@[simp] theorem line_one : line P Q 1 = Q := by simp [line]

@[simp] theorem line_self (t : ℝ) : line P P t = P := by simp [line]

theorem line_reverse (t : ℝ) : line P Q t = line Q P (1-t) := by
  simpa [sub_eq_add_neg] using line_line Q P 1 0 t

theorem mid_comm : mid P Q = mid Q P := by
  rw [mid, line_reverse, mid]
  norm_num

@[simp] theorem mid_self : mid P P = P := line_self ..

theorem Point.dist_comm : dist P Q = dist Q P := by simpa using dist_line Q P 1 0

@[simp] theorem Point.dist_self : dist P P = 0 := by simp [dist_eq]

theorem Point.dist_nonneg : 0 ≤ dist P Q := norm_nonneg _

@[simp]
theorem Point.dist_eq_zero : dist P Q = 0 ↔ P = Q := by
  rw [dist_eq, norm_eq_zero, ← log_one, log_injective.eq_iff, inv_smul_eq_iff, frame_smul_one]
  exact eq_comm

end OAI.Probability.Langlands.Cov
