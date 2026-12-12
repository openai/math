module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.CayleyBasis

/-!
# Complex matrix representation for dimer frames

Conjugate the real determinant-one action into the complex frame. On
integral deck transformations this representation is the contragredient
of the action on digit labels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Schanuel Schanuel.EllipticReturn Matrix
open scoped MatrixGroups

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

def dimerBasis : Mat := !![-Complex.I, 1; Complex.I, 1]
def inverseDimerBasis : Mat := !![Complex.I/2, 1/2; -Complex.I/2, 1/2]

theorem inverseDimerBasis_mul_transpose : inverseDimerBasis * dimerBasisᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inverseDimerBasis, dimerBasis, mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem transpose_dimerBasis_mul_inverse : dimerBasisᵀ * inverseDimerBasis = 1 := mul_eq_one_comm.mp inverseDimerBasis_mul_transpose

def dimerFrameRepresentation : SL(2, ℝ) →* Mat where
  toFun h := inverseDimerBasis * h.val.map Complex.ofRealHom * dimerBasisᵀ
  map_one' := by rw [SpecialLinearGroup.coe_one, Matrix.map_one, mul_one, inverseDimerBasis_mul_transpose] <;> simp
  map_mul' _ _ := by
    rw [SpecialLinearGroup.coe_mul, Matrix.map_mul]
    simp_rw [mul_assoc]
    rw [← mul_assoc dimerBasisᵀ, transpose_dimerBasis_mul_inverse, one_mul]

theorem dimerFrameRepresentation_apply (h) : dimerFrameRepresentation h = inverseDimerBasis * h.val.map Complex.ofRealHom * dimerBasisᵀ := rfl

@[simp] theorem det_dimerFrameRepresentation (h) : (dimerFrameRepresentation h).det = 1 := by
  have m : (h.val.map Complex.ofRealHom).det = Complex.ofRealHom h.val.det :=
    (Complex.ofRealHom.map_det h.val).symm
  rw [dimerFrameRepresentation_apply, det_mul, det_mul, m, h.property, map_one, mul_one,
    ← det_mul, inverseDimerBasis_mul_transpose, det_one]

theorem dimerBasis_eq : dimerBasis = basis.map GaussianInt.toComplex := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dimerBasis, basis]

theorem dimerFrameRepresentation_deck (d : Deck) :
    dimerFrameRepresentation ((d : SL(2, ℤ)) : SL(2, ℝ)) = (((cayley d)⁻¹).val.map GaussianInt.toComplex)ᵀ := by
  have h := cayley_mul d⁻¹
  rw [map_inv, Subgroup.coe_inv] at h
  replace h := congrArg (fun x => x.map GaussianInt.toComplex) h
  rw [Matrix.map_mul, Matrix.map_mul, ← dimerBasis_eq] at h
  rw [dimerFrameRepresentation_apply, mul_assoc]
  have m :
      ((d : SL(2, ℤ)) : SL(2, ℝ)).val.map Complex.ofRealHom =
        ((contra ((d : SL(2, ℤ))⁻¹)).map GaussianInt.toComplex)ᵀ := by
    ext; simp
  rw [m, ← transpose_mul, ← h, transpose_mul, ← mul_assoc, inverseDimerBasis_mul_transpose, one_mul]
