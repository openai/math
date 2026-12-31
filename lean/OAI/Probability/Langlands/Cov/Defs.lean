module

public import OAI.Probability.Langlands.Herm.HermitianSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Covariances and change of frame

Basic data of the complex positive cone used in Papers 8 & 9.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

/-- Positive definite covariance. -/
@[ext]
structure Point (ι : Type*) where
  val : Matrix ι ι ℂ
  posDef : val.PosDef

/-- Frames; `F • Q` means change of coordinates by `F`. -/
abbrev Frame (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.GeneralLinearGroup ι ℂ

variable {ι κ : Type*}

namespace Point

/-- Matrix as Hermitian vector. -/
def herm (Q : Point ι) : Herm ι := .mk Q.val Q.posDef.isHermitian

@[simp] theorem val_herm (Q : Point ι) : Q.herm.val = Q.val := rfl

@[simp] theorem conjTranspose_val (Q : Point ι) : Q.valᴴ = Q.val := Q.posDef.isHermitian

/-- Principal submatrix. -/
def sub (Q : Point ι) (i : κ ↪ ι) : Point κ :=
  ⟨_, Q.posDef.submatrix i.injective⟩

@[simp]
theorem val_sub (Q : Point ι) (i : κ ↪ ι) :
    (Q.sub i).val = Q.val.submatrix i i := rfl

/-- Reindex a covariance. -/
def reindex (Q : Point ι) (i : ι ≃ κ) : Point κ :=
  Q.sub i.symm.toEmbedding

@[simp]
theorem val_reindex (Q : Point ι) (i : ι ≃ κ) :
    (Q.reindex i).val = Matrix.reindex i i Q.val := rfl

instance : TopologicalSpace (Point ι) := .induced val inferInstance

theorem isEmbedding_val : Topology.IsEmbedding (val (ι := ι)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ Point.ext h⟩

@[fun_prop] theorem continuous_val : Continuous (val (ι := ι)) :=
  isEmbedding_val.continuous

instance : T2Space (Point ι) := isEmbedding_val.t2Space

variable [DecidableEq ι]

instance : One (Point ι) := ⟨⟨1, Matrix.PosDef.one⟩⟩

@[simp] theorem val_one : (1 : Point ι).val = 1 := rfl

variable [Fintype ι]

theorem isUnit (Q : Point ι) : IsUnit Q.val := Q.posDef.isUnit

/-- The matrix itself as a frame-change. -/
def unit (Q : Point ι) : Frame ι := Q.isUnit.unit

@[simp] theorem coe_unit (Q : Point ι) : (Q.unit : Matrix ι ι ℂ) = Q.val := rfl

instance : Inv (Point ι) where
  inv Q := ⟨Q.val⁻¹, Q.posDef.inv⟩

@[simp] theorem val_inv (Q : Point ι) : Q⁻¹.val = Q.val⁻¹ := rfl

instance : SMul (Frame ι) (Point ι) where
  smul F Q := ⟨_, Q.posDef.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit F.isUnit)⟩

@[simp]
theorem val_smul (F : Frame ι) (Q : Point ι) :
    (F • Q).val = (F : Matrix ι ι ℂ) * Q.val * (F : Matrix ι ι ℂ)ᴴ := rfl

instance : MulAction (Frame ι) (Point ι) where
  one_smul Q := Point.ext <| by simp
  mul_smul F G Q := Point.ext <| by simp [Matrix.mul_assoc]

end Point

variable [DecidableEq ι]

/-- Diagonal covariance with log standard deviations `t`. -/
def diag (t : ι → ℝ) : Point ι :=
  ⟨Matrix.diagonal fun i ↦ Real.exp (2 * t i),
    Matrix.PosDef.diagonal (fun i ↦ by exact_mod_cast Real.exp_pos (2 * t i))⟩

@[simp]
theorem val_diag (t : ι → ℝ) :
    (diag t).val = Matrix.diagonal fun i ↦ (Real.exp (2 * t i) : ℂ) := rfl

@[simp] theorem diag_zero : diag (0 : ι → ℝ) = 1 := Point.ext <| by simp

end OAI.Probability.Langlands.Cov
