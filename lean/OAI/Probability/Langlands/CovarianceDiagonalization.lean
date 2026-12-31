module

public import OAI.Probability.Langlands.Cov.Invariance
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Diagonalization of covariance pairs
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open scoped Matrix Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type*} [DecidableEq ι]

/-- Hermitian diagonal velocity. -/
def Herm.diag (s : ι → ℝ) : Herm ι :=
  .mk (Matrix.diagonal fun i ↦ s i) (by simp [Matrix.IsHermitian])

@[simp]
theorem Herm.val_diag (s : ι → ℝ) :
    (diag s).val = Matrix.diagonal fun i ↦ (s i : ℂ) := rfl

variable [Fintype ι]

@[simp]
theorem Herm.inner_diag (s t : ι → ℝ) :
    inner ℝ (diag s) (diag t) = ∑ i, s i * t i := by
  simp [inner_eq_trace, Matrix.diagonal_mul_diagonal, Matrix.trace]

omit [Fintype ι] in
theorem Herm.smul_diag (s : ι → ℝ) (r : ℝ) :
    r • diag s = diag (r • s) := by
  ext i j
  by_cases i = j <;> simp [*, Complex.real_smul]

namespace Cov

variable (s t : ι → ℝ)

@[simp]
theorem exp_diag : exp (Herm.diag s) = diag s := by
  apply Point.ext
  rw [val_exp, ← Herm.val_smul, Herm.smul_diag, Herm.val_diag, Matrix.exp_diagonal, val_diag]
  congr 1
  funext i
  have aux (f : ι → ℂ) : NormedSpace.exp f i = Complex.exp (f i) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalRingHom _ i) (continuous_apply i) _
  simp [aux]

@[simp] theorem log_diag : log (diag s) = Herm.diag s := by rw [← exp_diag, log_exp]

@[simp] theorem pow_diag (r : ℝ) : pow (diag s) r = diag (r • s) := by simp [pow, Herm.smul_diag]

theorem frame_diag_smul :
    (diag s).frame • diag t = diag (s+t) := by
  apply Point.ext
  rw [Point.val_smul, Point.coe_frame, Point.conjTranspose_val, root, pow_diag]
  simp only [val_diag, Matrix.diagonal_mul_diagonal, Pi.smul_apply, smul_eq_mul]
  congr 1
  funext i
  simp only [Pi.add_apply, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem inv_frame_diag_smul :
    (diag s).frame⁻¹ • diag t = diag (t-s) := by
  rw [inv_smul_eq_iff, frame_diag_smul, add_sub_cancel]

theorem line_diag (r : ℝ) :
    line (diag s) (diag t) r = diag (s + r • (t-s)) := by
  rw [line, inv_frame_diag_smul, pow_diag, frame_diag_smul]

theorem dist_diag_sq :
    dist (diag s) (diag t) ^ 2 = ∑ i, (t i - s i) ^ 2 := by
  rw [dist_eq, inv_frame_diag_smul, log_diag, ← real_inner_self_eq_norm_sq, Herm.inner_diag]
  simp [sq]

/-- Spectral theorem in covariance coordinates. -/
theorem spectral (Q : Point ι) :
    ∃ (U : Frame ι) (s : ι → ℝ), U • (1 : Point ι) = (1 : Point ι) ∧ U • diag s = Q := by
  let h := (log Q).isHermitian
  let V := h.eigenvectorUnitary
  let U := Unitary.toUnits V
  have hu : U • (1 : Point ι) = (1 : Point ι) := by
    apply Point.ext
    simp only [Point.val_smul, Point.val_one, mul_one]
    exact V.prop.2
  refine ⟨U, h.eigenvalues, hu, log_injective (Herm.ext ?_)⟩
  rw [log_of_fix_one _ hu, log_diag]
  exact h.spectral_theorem.symm

/-- Simultaneous diagonalization of a pair. -/
theorem simultaneous (P Q : Point ι) :
    ∃ (F : Frame ι) (s : ι → ℝ), F • (1 : Point ι) = P ∧ F • diag s = Q := by
  obtain ⟨U, s, hu, hs⟩ := spectral (P.frame⁻¹ • Q)
  exact ⟨P.frame * U, s, by simp [mul_smul, hu], by simp [mul_smul, hs]⟩

end Cov

end OAI.Probability.Langlands
