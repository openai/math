module

public import OAI.NumberTheory.Langlands.Schatten.Matrix
public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.SingularValuesBasic
import OAI.NumberTheory.Langlands.FourierNorm
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Schur estimate for the nuclear norm

P3 (nuc:schur). Expand singular value decompositions; apply ordinary Schur
orthogonality and the arithmetic-geometric inequality to pairs of matrix
coefficients.
-/

public section

namespace OAI.NumberTheory.Langlands.UDual

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory Langlands.Schatten
open scoped Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (X : UDual G)

lemma schur_sq (U V : Matrix.unitaryGroup (Fin X.dim) ℂ) (i j : Fin X.dim) :
    ∫ g, ‖(U.val * X.ρ g * V.val) i j‖ ^ 2 ∂haarProb G = (X.dim : ℝ)⁻¹ := by
  let A : X.Mat := V.val * Matrix.single j i (1 : ℂ) * U.val
  have h (g : G) : X.poly A g = X.dim * (U.val * X.ρ g * V.val) i j := by
    rw [poly_apply]
    unfold A
    rw [mul_assoc, mul_assoc V.val, Matrix.trace_mul_comm, mul_assoc,
      Matrix.trace_single_mul, one_smul]
  have hA : ‖A‖ ^ 2 = 1 := by
    unfold A
    rw [Matrix.frobenius_norm_mul_unitary _ U.2, Matrix.frobenius_norm_unitary_mul V.2,
      Matrix.frobenius_norm_sq]
    simp [Matrix.single, ite_and, apply_ite (‖·‖), ite_pow]
  have hd : (X.dim : ℝ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [sq, mul_assoc _ _ (_⁻¹), mul_inv_cancel₀ hd, ← sq]
  simpa only [h, norm_mul, Complex.norm_natCast, mul_pow, integral_const_mul, hA] using
    X.integral_norm_sq_poly A

private lemma diag_est
    (a b : Fin X.dim → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (f g : G → X.Mat) (hf : Continuous f) (hg : Continuous g)
    (hff : ∀ i j, ∫ x, ‖f x i j‖ ^ 2 ∂haarProb G = (X.dim : ℝ)⁻¹)
    (hgg : ∀ i j, ∫ x, ‖g x i j‖ ^ 2 ∂haarProb G = (X.dim : ℝ)⁻¹) :
    ∫ x, ‖(Matrix.diagonal (fun i => (a i : ℂ)) * f x *
        (Matrix.diagonal (fun i => (b i : ℂ)) * g x)).trace‖ ∂haarProb G ≤
      (∑ i, a i) * (∑ j, b j) / X.dim := by
  let p i j x := a i * b j * ((‖f x i j‖ ^ 2 + ‖g x j i‖ ^ 2) / 2)
  have if₂ i j := integrable_haarProb_continuous ((hf.matrix_elem i j).norm.pow 2)
  have ig₂ j i := integrable_haarProb_continuous ((hg.matrix_elem j i).norm.pow 2)
  have ip i j : Integrable (p i j) (haarProb G) :=
    (((if₂ i j).add (ig₂ j i)).div_const _).const_mul _
  calc
    _ ≤ ∫ x, ∑ i, ∑ j, p i j x ∂haarProb G := by
      apply integral_mono
      · exact integrable_haarProb_continuous
          (((continuous_const.mul hf).mul (continuous_const.mul hg)).matrix_trace.norm)
      · exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => ip _ _
      · intro x
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [Matrix.diagonal_mul, Matrix.diagonal_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ha i),
          Real.norm_of_nonneg (hb j), mul_mul_mul_comm]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i) (hb j))
        linarith only [sq_nonneg (‖f x i j‖ - ‖g x j i‖)]
    _ = _ := by
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => ip _ _,
        Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun _ _ => ip _ _, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold p
      rw [integral_const_mul, integral_div, integral_add (by exact if₂ i j) (by exact ig₂ j i), hff, hgg]
      ring

theorem norm_trace_conj_le (A B : X.Mat) :
    ∫ x, ‖(A * X.ρ x * B * X.ρ x⁻¹).trace‖ ∂haarProb G ≤
      traceNorm (matrixOp A) * traceNorm (matrixOp B) / X.dim := by
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin X.dim)) = X.dim := by simp
  rw [traceNorm_eq_sum _ hd, traceNorm_eq_sum _ hd, matrixOp_linear, matrixOp_linear]
  obtain ⟨U, V, he⟩ := A.exists_svd_diagonal (Equiv.refl _)
  obtain ⟨U', V', he'⟩ := B.exists_svd_diagonal (Equiv.refl _)
  have hc : Continuous X.ρ := X.urep.continuous_ρ
  apply le_of_eq_of_le _ (diag_est X _ _
    (fun i => A.toEuclideanLin.singularValues_nonneg i)
    (fun i => B.toEuclideanLin.singularValues_nonneg i)
    (fun x => V.val * X.ρ x * U'.val)
    (fun x => V'.val * X.ρ x⁻¹ * U.val)
    ((continuous_const.mul hc).mul continuous_const)
    ((continuous_const.mul (hc.comp continuous_inv)).mul continuous_const)
    (X.schur_sq V U') (fun i j =>
      (integral_inv_eq_self (fun x => ‖(V'.val * X.ρ x * U.val) i j‖ ^ 2) _).trans
        (X.schur_sq V' U i j)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  apply congrArg (‖·‖)
  conv_lhs => rw [he, he']
  simp only [Matrix.mul_assoc, Equiv.refl_apply]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rfl

end OAI.NumberTheory.Langlands.UDual
