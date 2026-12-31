module

public import OAI.Probability.Langlands.CovarianceProducts
public import OAI.Probability.Langlands.Cov.Ray
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Duality on covariances
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

variable (F G : Frame ι) (P Q : Point ι)

/-- Inverse adjoint frame. -/
def dual : Frame ι where
  val := ((F⁻¹ : Frame ι) : Mat)ᴴ
  inv := (F : Mat)ᴴ
  val_inv := by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  inv_val := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]

theorem coe_dual : (dual F : Mat) = ((F : Mat)⁻¹)ᴴ := by
  rw [← Matrix.GeneralLinearGroup.coe_inv]
  rfl

@[simp] theorem dual_one : dual (1 : Frame ι) = 1 := Units.ext (by simp [coe_dual])

@[simp] theorem dual_mul : dual (F * G) = dual F * dual G :=
  Units.ext (by simp [coe_dual, Matrix.mul_inv_rev])

@[simp] theorem dual_inv : dual F⁻¹ = (dual F)⁻¹ := Units.ext rfl

@[simp] theorem dual_dual : dual (dual F) = F := Units.ext (Matrix.conjTranspose_conjTranspose _)

@[simp] theorem inv_one_point : (1 : Point ι)⁻¹ = 1 := Point.ext (by simp)

theorem Point.isUnit_det : IsUnit P.val.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

instance : InvolutiveInv (Point ι) where
  inv_inv P := Point.ext (Matrix.nonsing_inv_nonsing_inv _ P.isUnit_det)

theorem inv_smul_point : (F • P)⁻¹ = dual F • P⁻¹ := Point.ext <| by
  simp [coe_dual, Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

@[simp] theorem exp_neg (H : Herm ι) : exp (-H) = (exp H)⁻¹ :=
  Point.ext (by simp [val_exp, Matrix.exp_neg])

@[simp] theorem log_inv : log P⁻¹ = -log P := by
  rw [← exp_log P, ← exp_neg, log_exp, log_exp]

@[simp] theorem pow_inv_point (t : ℝ) : pow P⁻¹ t = (pow P t)⁻¹ := by simp [pow]

@[simp] theorem root_inv : root P⁻¹ = (root P)⁻¹ := pow_inv_point ..

@[simp] theorem frame_inv : P⁻¹.frame = dual P.frame :=
  Units.ext (by simp [coe_dual, Matrix.conjTranspose_nonsing_inv])

@[simp] theorem line_inv (t : ℝ) : line P⁻¹ Q⁻¹ t = (line P Q t)⁻¹ := by
  simp [line, ← dual_inv, ← inv_smul_point]

@[simp] theorem dist_inv : dist P⁻¹ Q⁻¹ = dist P Q := by
  simp [dist_eq, ← dual_inv, ← inv_smul_point]

theorem inv_ray (H : Herm ι) (t : ℝ) :
    (ray F H t)⁻¹ = ray (dual F) (-H) t := by simp [ray, inv_smul_point]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

@[simp]
theorem dual_prod (H : Frame κ) : dual (F.prod H) = (dual F).prod (dual H) :=
  Units.ext <| by
    rw [coe_dual, ← Matrix.GeneralLinearGroup.coe_inv]
    simp only [coe_dual, ← Matrix.GeneralLinearGroup.coe_inv, Frame.inv_prod,
      Frame.coe_prod, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

@[simp]
theorem inv_prod (R : Point κ) : (P.prod R)⁻¹ = P⁻¹.prod R⁻¹ := by
  apply log_injective
  rw [log_inv, log_prod, log_prod, log_inv, log_inv]
  simpa using Herm.smul_prod (log P) (log R) (-1)

end OAI.Probability.Langlands.Cov
