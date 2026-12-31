module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Coord

/-!
# Passage to ambient block matrices
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable (X Y : M.Rect ι κ)

@[simp] lemma strip_apply (i j) : M.strip X i j = (X i j).val := rfl

lemma strip_injective : Function.Injective (M.strip (ι := ι) (κ := κ)) := by
  intro A B h
  ext i j : 1
  exact Mat.ext (congrArg (fun X => X i j) h)

def stripLinear : M.Rect ι κ →ₗ[ℝ] MatrixVolume.Rect M.n ι κ where
  toFun := M.strip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma stripLinear_apply : M.stripLinear X = M.strip X := rfl

@[simp] lemma strip_zero : M.strip (0 : M.Rect ι κ) = 0 := rfl
@[simp] lemma strip_add : M.strip (X+Y) = M.strip X + M.strip Y := rfl
@[simp] lemma strip_sub : M.strip (X-Y) = M.strip X - M.strip Y := rfl
@[simp] lemma strip_neg : M.strip (-X) = -M.strip X := rfl
@[simp] lemma strip_smul (r : ℝ) : M.strip (r • X) = r • M.strip X := rfl

lemma strip_sum (s : Finset τ) (A : τ → M.Rect ι κ) :
    M.strip (∑ i ∈ s, A i) = ∑ i ∈ s, M.strip (A i) :=
  map_sum M.stripLinear ..

@[simp] lemma strip_one [DecidableEq ι] : M.strip (1 : M.Sq ι) = 1 := by
  ext i j : 1
  by_cases h : i = j <;> simp [one_apply, h]

@[simp] lemma strip_conjTranspose : M.strip Xᴴ = (M.strip X)ᴴ := rfl

lemma strip_mul [Fintype κ] (Z : M.Rect κ τ) :
    M.strip (X * Z) = M.strip X * M.strip Z := by
  ext i j : 1
  simp [mul_apply]

lemma strip_submatrix {ρ : Type} (f : τ → ι) (g : ρ → κ) :
    M.strip (X.submatrix f g) = (M.strip X).submatrix f g := rfl

@[simp] lemma hermitian_strip (A : M.Sq ι) :
    (M.strip A).IsHermitian ↔ A.IsHermitian := by
  rw [IsHermitian, ← strip_conjTranspose, M.strip_injective.eq_iff, IsHermitian]

lemma strip_square (x : M.Probe ι) :
    M.strip (M.square x) = MatrixVolume.sqr (fun i => (x i).val) := rfl

lemma strip_attach (A : M.Sq ι) (B) (C : M.Sq κ) :
    M.strip (M.attach A B C) =
      MatrixVolume.attach (M.strip A) (M.strip B) (M.strip C) := by
  ext (i|i) (j|j) : 1 <;> rfl

lemma flat_eq : M.flat X = MatrixVolume.flat (M.strip X) := rfl

lemma flat_apply (i j) :
    M.flat X i j = (X i.1 j.1).val i.2 j.2 := rfl

lemma flat_injective : Function.Injective (M.flat (ι := ι) (κ := κ)) :=
  MatrixVolume.flat.injective.comp M.strip_injective

def flatLinear : M.Rect ι κ →ₗ[ℝ] Matrix (ι × Fin M.n) (κ × Fin M.n) ℂ where
  toFun := M.flat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma flatLinear_apply : M.flatLinear X = M.flat X := rfl

@[simp] lemma flat_zero : M.flat (0 : M.Rect ι κ) = 0 := rfl
@[simp] lemma flat_add : M.flat (X+Y) = M.flat X + M.flat Y := rfl
@[simp] lemma flat_sub : M.flat (X-Y) = M.flat X - M.flat Y := rfl
@[simp] lemma flat_neg : M.flat (-X) = -M.flat X := rfl
@[simp] lemma flat_smul (r : ℝ) : M.flat (r • X) = r • M.flat X := rfl
@[simp] lemma flat_conjTranspose : M.flat Xᴴ = (M.flat X)ᴴ := rfl

lemma flat_submatrix {ρ : Type} (f : τ → ι) (g : ρ → κ) :
    M.flat (X.submatrix f g) =
      (M.flat X).submatrix (Prod.map f id) (Prod.map g id) := rfl

@[simp] lemma hermitian_flat (A : M.Sq ι) :
    (M.flat A).IsHermitian ↔ A.IsHermitian := by
  rw [IsHermitian, ← flat_conjTranspose, M.flat_injective.eq_iff, IsHermitian]

@[fun_prop] lemma continuous_strip : Continuous (M.strip (ι := ι) (κ := κ)) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [strip_apply]
  fun_prop

@[fun_prop] lemma continuous_flat : Continuous (M.flat (ι := ι) (κ := κ)) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [flat_apply]
  fun_prop

lemma flat_mul [Fintype κ] (Z : M.Rect κ τ) :
    M.flat (X * Z) = M.flat X * M.flat Z := by
  ext i j
  simp only [mul_apply, flat_apply, Mat.val_sum, Mat.val_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

@[simp] lemma flat_one [DecidableEq ι] : M.flat (1 : M.Sq ι) = 1 := by
  rw [flat_eq, strip_one]
  exact Matrix.comp_one

section inverse

variable [Fintype ι] [DecidableEq ι]

def flatHom : M.Sq ι →⋆ₐ[ℝ] Matrix (ι × Fin M.n) (ι × Fin M.n) ℂ where
  toFun := M.flat
  map_zero' := M.flat_zero
  map_add' := M.flat_add
  map_one' := M.flat_one
  map_mul' X Y := M.flat_mul X Y
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, flat_smul, flat_one]
  map_star' _ := rfl

@[simp] lemma flatHom_apply (A : M.Sq ι) : M.flatHom A = M.flat A := rfl

lemma inv_eq (A : M.Sq ι) : M.inv A = Ring.inverse A := by
  unfold inv; congr!

lemma isUnit_of_injective (A : M.Sq ι)
    (hinj : Function.Injective (LinearMap.mulLeft ℝ A)) : IsUnit A := by
  obtain ⟨B, hB⟩ := LinearMap.surjective_of_injective hinj 1
  change A * B = 1 at hB
  refine ⟨⟨A, B, hB, hinj ?_⟩, rfl⟩
  change A * (B * A) = A * 1
  rw [← mul_assoc, hB, one_mul, mul_one]

lemma isUnit_flat (A : M.Sq ι) : IsUnit (M.flat A) ↔ IsUnit A := by
  constructor
  · intro hu
    apply M.isUnit_of_injective
    intro B C h
    change A * B = A * C at h
    apply M.flat_injective
    apply hu.mul_left_cancel
    rw [← M.flat_mul, ← M.flat_mul, h]
  · intro hu
    rw [← flatHom_apply]
    exact hu.map M.flatHom

lemma mul_inv {A : M.Sq ι} (h : IsUnit A) : A * M.inv A = 1 := by
  rw [M.inv_eq, Ring.mul_inverse_cancel A h]

lemma inv_mul {A : M.Sq ι} (h : IsUnit A) : M.inv A * A = 1 := by
  rw [M.inv_eq, Ring.inverse_mul_cancel A h]

lemma flat_inv (A : M.Sq ι) : M.flat (M.inv A) = (M.flat A)⁻¹ := by
  by_cases h : IsUnit A
  · symm
    apply Matrix.inv_eq_right_inv
    rw [← M.flat_mul, M.mul_inv h, M.flat_one]
  · rw [M.inv_eq, Ring.inverse_non_unit _ h, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ ((M.isUnit_flat A).not.mpr h), M.flat_zero]

lemma inv_eq_of_mul_eq_one {A B : M.Sq ι} (h : A * B = 1) : M.inv A = B := by
  apply M.flat_injective
  rw [M.flat_inv]
  apply Matrix.inv_eq_right_inv
  rw [← M.flat_mul, h, M.flat_one]

@[simp] lemma inv_one : M.inv (1 : M.Sq ι) = 1 :=
  M.inv_eq_of_mul_eq_one (one_mul _)

lemma det_eq (A : M.Sq ι) :
    M.det A = (M.flat A).det.re ^ (M.a / M.n) := by
  unfold det; congr!

@[simp] lemma det_one : M.det (1 : M.Sq ι) = 1 := by simp [M.det_eq]

end inverse

section reindex

variable [Fintype ι] (A : M.Sq ι)

lemma inv_conjTranspose : M.inv Aᴴ = (M.inv A)ᴴ := by
  classical
  apply M.flat_injective
  simp [M.flat_inv, conjTranspose_nonsing_inv]

lemma hermitian_inv (h : A.IsHermitian) : (M.inv A).IsHermitian := by
  rw [IsHermitian, ← M.inv_conjTranspose, h.eq]

omit [Fintype ι] in
lemma flat_submatrix_equiv (e : κ ≃ ι) :
    M.flat (A.submatrix e e) =
      (M.flat A).submatrix (e.prodCongr (.refl _)) (e.prodCongr (.refl _)) := rfl

lemma inv_submatrix_equiv [Fintype κ] (e : κ ≃ ι) :
    M.inv (A.submatrix e e) = (M.inv A).submatrix e e := by
  classical
  apply M.flat_injective
  rw [M.flat_inv, M.flat_submatrix_equiv, Matrix.inv_submatrix_equiv,
    M.flat_submatrix_equiv, M.flat_inv]

lemma det_submatrix_equiv [Fintype κ] (e : κ ≃ ι) :
    M.det (A.submatrix e e) = M.det A := by
  classical
  rw [M.det_eq, M.det_eq, M.flat_submatrix_equiv, Matrix.det_submatrix_equiv_self]

@[simp] lemma det_of_isEmpty [IsEmpty ι] : M.det A = 1 := by
  classical
  rw [show A = 1 from Subsingleton.elim .., M.det_one]

end reindex
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
