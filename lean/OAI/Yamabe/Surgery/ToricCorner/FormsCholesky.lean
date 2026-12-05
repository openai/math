module

public import OAI.Yamabe.Surgery.ToricCorner.FormsPullback

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

namespace MetricCoefficients

def secondScale (d : MetricCoefficients) : ℝ := Real.sqrt (d.matrix 1 1)
def firstScale (d : MetricCoefficients) : ℝ := Real.sqrt d.matrix.det / d.secondScale
def shearCoefficient (d : MetricCoefficients) : ℝ := d.matrix 1 0 / d.matrix 1 1

def lower (d : MetricCoefficients) : Mat :=
    !![d.firstScale, 0; d.secondScale * d.shearCoefficient, d.secondScale]

variable {d : MetricCoefficients}

theorem IsPositive.m_pos (h : d.IsPositive) : 0 < d.secondScale :=
  Real.sqrt_pos.mpr (h.diag_pos 1)
theorem IsPositive.l_pos (h : d.IsPositive) : 0 < d.firstScale :=
  div_pos (Real.sqrt_pos.mpr h.det_pos) h.m_pos

theorem IsPositive.sqrt_det (h : d.IsPositive) :
    Real.sqrt d.matrix.det = d.firstScale * d.secondScale :=
  (div_mul_cancel₀ _ h.m_pos.ne').symm

theorem IsPositive.lower_det (h : d.IsPositive) : d.lower.det = Real.sqrt d.matrix.det := by
  rw [h.sqrt_det]
  simp [lower, Matrix.det_fin_two]

theorem IsPositive.lower_unit (h : d.IsPositive) : IsUnit d.lower.det := by
  rw [h.lower_det]
  exact isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr h.det_pos).ne'

theorem IsPositive.m_sq (h : d.IsPositive) : d.secondScale^2 = d.matrix 1 1 :=
  Real.sq_sqrt (h.diag_pos 1).le

theorem IsPositive.l_sq (h : d.IsPositive) : d.firstScale^2 = d.matrix.det / d.matrix 1 1 := by
  rw [firstScale, div_pow, h.m_sq, Real.sq_sqrt h.det_pos.le]

def shearMatrix (a b z : ℝ) : Mat :=
  !![a^2 + b^2*z^2, b^2*z; b^2*z, b^2]

theorem IsPositive.U_shear (h : d.IsPositive) :
    d.matrix = shearMatrix d.firstScale d.secondScale d.shearCoefficient := by
  have hn := (h.diag_pos 1).ne'
  unfold shearMatrix
  rw [h.l_sq, h.m_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two, shearCoefficient, h.swap 0 1]
    <;> field_simp
  ring

theorem IsPositive.U_lower (h : d.IsPositive) : d.matrix = d.lowerᵀ * d.lower := by
  rw [h.U_shear]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lower, shearMatrix] <;> ring

section
variable {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : d.matrix = shearMatrix a b z)

include hu
theorem det_shear : d.matrix.det = (a*b)^2 := by
  rw [hu]
  simp [shearMatrix, Matrix.det_fin_two]
  ring

include hb
theorem secondScale_shear : d.secondScale = b := by
  rw [secondScale, hu]
  simpa [shearMatrix] using Real.sqrt_sq hb.le

theorem shearCoefficient_shear : d.shearCoefficient = z := by
  rw [shearCoefficient, hu]
  simp [shearMatrix]
  field_simp

include ha
theorem l_shear : d.firstScale = a := by
  rw [firstScale, det_shear hu, secondScale_shear hb hu, Real.sqrt_sq (mul_pos ha hb).le]
  field_simp

theorem good_shear : d.IsPositive := by
  rw [good_iff, det_shear hu, hu]
  exact ⟨rfl, add_pos_of_pos_of_nonneg (by positivity) (by positivity), by positivity⟩
end

theorem IsPositive.inv_U (h : d.IsPositive) :
    d.matrix⁻¹ = d.lower⁻¹ * d.lowerᵀ⁻¹ := by
  rw [h.U_lower, Matrix.mul_inv_rev]

theorem IsPositive.lower_inv (h : d.IsPositive) :
    d.lower⁻¹ = !![d.firstScale⁻¹, 0; -d.shearCoefficient/d.firstScale, d.secondScale⁻¹] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, h.lower_det, h.sqrt_det, Matrix.adjugate_fin_two]
  have hl := h.l_pos
  have hm := h.m_pos
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower] <;> field_simp

theorem IsPositive.inv_U_explicit (h : d.IsPositive) :
    d.matrix⁻¹ = !![d.firstScale⁻¹^2, -d.shearCoefficient * d.firstScale⁻¹^2; -d.shearCoefficient * d.firstScale⁻¹^2, d.secondScale⁻¹^2 + d.shearCoefficient^2 * d.firstScale⁻¹^2] := by
  rw [h.inv_U, ← Matrix.transpose_nonsing_inv, h.lower_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring

theorem IsPositive.momentumNormSq_explicit (h : d.IsPositive) (x : Vec) :
    d.momentumNormSq x = (d.firstScale * x 0)^2 + (d.secondScale * (x 1 + d.shearCoefficient * x 0))^2 := by
  rw [momentumNormSq, h.U_shear]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, shearMatrix]
  ring

theorem IsPositive.sq_angularNorm_explicit (h : d.IsPositive) (x : Vec) :
    d.angularNorm x ^ 2 = (d.firstScale⁻¹ * (x 0 - d.shearCoefficient * x 1))^2 + (d.secondScale⁻¹ * x 1)^2 := by
  rw [h.sq_angularNorm, h.inv_U_explicit]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem IsPositive.first_le_angularNorm (h : d.IsPositive) (x : Vec) :
    |d.firstScale⁻¹ * (x 0 - d.shearCoefficient * x 1)| ≤ d.angularNorm x := by
  apply le_of_sq_le_sq _ (angularNorm_nonneg d x)
  rw [sq_abs, h.sq_angularNorm_explicit]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem IsPositive.second_le_angularNorm (h : d.IsPositive) (x : Vec) :
    |d.secondScale⁻¹ * x 1| ≤ d.angularNorm x := by
  apply le_of_sq_le_sq _ (angularNorm_nonneg d x)
  rw [sq_abs, h.sq_angularNorm_explicit]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable {n : WithTop ℕ∞}

theorem contDiff_entry (i j : Fin 2) :
    ContDiff ℝ n (fun d : MetricCoefficients => d.matrix i j) := by
  simp only [matrix, Matrix.of_apply]
  fun_prop

theorem IsPositive.m_contDiffAt (h : d.IsPositive) : ContDiffAt ℝ n secondScale d :=
  (contDiff_entry 1 1).contDiffAt.sqrt (h.diag_pos 1).ne'

theorem IsPositive.c_contDiffAt (h : d.IsPositive) : ContDiffAt ℝ n shearCoefficient d :=
  (contDiff_entry 1 0).contDiffAt.div (contDiff_entry 1 1).contDiffAt (h.diag_pos 1).ne'

theorem IsPositive.l_contDiffAt (h : d.IsPositive) : ContDiffAt ℝ n firstScale d :=
  (det_contDiff.contDiffAt.sqrt h.det_pos.ne').div h.m_contDiffAt h.m_pos.ne'

end MetricCoefficients
end Yamabe.Surgery.ToricCorner

end

end

end OAI
