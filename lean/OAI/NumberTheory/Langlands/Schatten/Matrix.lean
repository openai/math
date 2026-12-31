module

public import OAI.NumberTheory.Langlands.SchattenFinite
public import OAI.Analysis.Langlands.Frobenius

/-! # Matrix versions -/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped Matrix OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 m n l : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq n]

local notation "E" => EuclideanSpace 𝕜

/-- The operator associated to a matrix. -/
def matrixOp : Matrix m n 𝕜 ≃L[𝕜] E n →L[𝕜] E m :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

variable (A : Matrix m n 𝕜)

theorem matrixOp_eq : matrixOp A = A.toEuclideanLin.toContinuousLinearMap := rfl

theorem matrixOp_linear : (matrixOp A).toLinearMap = A.toEuclideanLin := rfl

theorem matrixOp_apply (x : E n) : matrixOp A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

theorem matrixOp_mul [DecidableEq l] (B : Matrix n l 𝕜) :
    matrixOp (A * B) = matrixOp A ∘L matrixOp B := by
  ext x
  simp [matrixOp_apply, Matrix.mulVec_mulVec]

theorem matrixOp_conjTranspose [DecidableEq m] :
    matrixOp Aᴴ = (matrixOp A).adjoint := by
  rw [matrixOp_eq, matrixOp_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.adjoint_toContinuousLinearMap _

theorem trace_matrixOp (A : Matrix n n 𝕜) :
    trace (matrixOp A) = A.trace := by
  rw [trace_eq, matrixOp_linear, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

theorem matrixOp_basis (i : m) (j : n) :
    matrixOp A (EuclideanSpace.basisFun n 𝕜 j) i = A i j := by
  simp [matrixOp_apply, EuclideanSpace.basisFun_apply]

theorem hsNorm_matrixOp : hsNorm (matrixOp A) = ‖A‖ := by
  rw [← Real.sqrt_sq (hsNorm_nonneg _),
    hsNorm_sq (matrixOp A) (EuclideanSpace.basisFun n 𝕜).toHilbertBasis]
  refine Eq.trans ?_ (Matrix.frobenius_norm_def A).symm
  simp only [tsum_fintype, OrthonormalBasis.coe_toHilbertBasis, PiLp.norm_sq_eq_of_L2,
    matrixOp_basis, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Finset.sum_comm]

/-- The trace-class operator associated to a matrix. -/
def matrixTC : Matrix m n 𝕜 ≃L[𝕜] TC 𝕜 (E n) (E m) :=
  matrixOp.trans (TC.ofFiniteDom _ _ _)

@[simp] theorem val_matrixTC : (matrixTC A).val = matrixOp A := rfl

/-- The Hilbert–Schmidt operator associated to a matrix (isometry, Frobenius norm). -/
def matrixHS : Matrix m n 𝕜 ≃ₗᵢ[𝕜] HS 𝕜 (E n) (E m) where
  toLinearEquiv := (matrixOp.trans (HS.ofFiniteDom _ _ _)).toLinearEquiv
  norm_map' := hsNorm_matrixOp

@[simp] theorem val_matrixHS : (matrixHS A).val = matrixOp A := rfl

theorem inner_matrixHS (B : Matrix m n 𝕜) :
    inner 𝕜 (matrixHS A) (matrixHS B) = (Aᴴ * B).trace := by
  classical
  rw [HS.inner_eq_trace, val_matrixHS, val_matrixHS, ← matrixOp_conjTranspose, ← matrixOp_mul,
    trace_matrixOp]

theorem norm_matrixTC : ‖matrixTC A‖ = traceNorm (matrixOp A) := rfl

theorem traceNorm_matrixOp_le : traceNorm (matrixOp A) ≤
    Real.sqrt (min (Fintype.card m) (Fintype.card n) : ℕ) * ‖A‖ := by
  rcases le_total (Fintype.card m) (Fintype.card n) with h | h
  · rw [min_eq_left h]
    simpa only [hsNorm_matrixOp, finrank_euclideanSpace] using
      traceNorm_le_hsNorm_finite_cod (matrixOp A)
  · rw [min_eq_right h]
    simpa only [hsNorm_matrixOp, finrank_euclideanSpace] using
      traceNorm_le_hsNorm_finite_dom (matrixOp A)

theorem norm_le_traceNorm_matrixOp : ‖A‖ ≤ traceNorm (matrixOp A) := by
  simpa only [hsNorm_matrixOp] using (isTraceClass_of_finite_dom (matrixOp A)).hsNorm_le

theorem norm_matrixOp_le : ‖matrixOp A‖ ≤ ‖A‖ := by
  simpa only [hsNorm_matrixOp] using (isHS_of_finite_dom (matrixOp A)).norm_le

end OAI.NumberTheory.Langlands.Schatten
