module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Blocks of a matrix

Rules for eliminating blocks and passing to diagonal blocks in GL.
Used with realizations of measured spaces among others.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {i j m n p q R S : Type*}

section
variable (A : Matrix (i ⊕ j) (m ⊕ n) R)

theorem toBlocks₁₁_zero [Zero R] :
    toBlocks₁₁ (0 : Matrix (i ⊕ j) (m ⊕ n) R) = 0 := rfl

theorem toBlocks₁₁_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₁₁ (1 : Matrix (m ⊕ n) (m ⊕ n) R) = 1 :=
  congrArg toBlocks₁₁ fromBlocks_one.symm

theorem toBlocks₁₁_map (f : R → S) :
    toBlocks₁₁ (A.map f) = A.toBlocks₁₁.map f := rfl

theorem toBlocks₁₁_transpose :
    toBlocks₁₁ Aᵀ = A.toBlocks₁₁ᵀ := rfl

theorem toBlocks₁₂_zero [Zero R] :
    toBlocks₁₂ (0 : Matrix (i ⊕ j) (m ⊕ n) R) = 0 := rfl

theorem toBlocks₁₂_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₁₂ (1 : Matrix (m ⊕ n) (m ⊕ n) R) = 0 :=
  congrArg toBlocks₁₂ fromBlocks_one.symm

theorem toBlocks₁₂_map (f : R → S) :
    toBlocks₁₂ (A.map f) = A.toBlocks₁₂.map f := rfl

theorem toBlocks₁₂_transpose :
    toBlocks₁₂ Aᵀ = A.toBlocks₂₁ᵀ := rfl

theorem toBlocks₂₁_zero [Zero R] :
    toBlocks₂₁ (0 : Matrix (i ⊕ j) (m ⊕ n) R) = 0 := rfl

theorem toBlocks₂₁_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₂₁ (1 : Matrix (m ⊕ n) (m ⊕ n) R) = 0 :=
  congrArg toBlocks₂₁ fromBlocks_one.symm

theorem toBlocks₂₁_map (f : R → S) :
    toBlocks₂₁ (A.map f) = A.toBlocks₂₁.map f := rfl

theorem toBlocks₂₁_transpose :
    toBlocks₂₁ Aᵀ = A.toBlocks₁₂ᵀ := rfl

theorem toBlocks₂₂_zero [Zero R] :
    toBlocks₂₂ (0 : Matrix (i ⊕ j) (m ⊕ n) R) = 0 := rfl

theorem toBlocks₂₂_one [DecidableEq m] [DecidableEq n] [Zero R] [One R] :
    toBlocks₂₂ (1 : Matrix (m ⊕ n) (m ⊕ n) R) = 1 :=
  congrArg toBlocks₂₂ fromBlocks_one.symm

theorem toBlocks₂₂_map (f : R → S) :
    toBlocks₂₂ (A.map f) = A.toBlocks₂₂.map f := rfl

theorem toBlocks₂₂_transpose :
    toBlocks₂₂ Aᵀ = A.toBlocks₂₂ᵀ := rfl

variable [NonUnitalNonAssocSemiring R] [Fintype m] [Fintype n]
variable (B : Matrix (m ⊕ n) (p ⊕ q) R)

theorem toBlocks₁₁_mul :
    (A * B).toBlocks₁₁ =
      A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]; rfl

theorem toBlocks₁₂_mul :
    (A * B).toBlocks₁₂ =
      A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]; rfl

theorem toBlocks₂₁_mul :
    (A * B).toBlocks₂₁ =
      A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁ := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]; rfl

theorem toBlocks₂₂_mul :
    (A * B).toBlocks₂₂ =
      A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]; rfl

end

section Tri
variable [NonUnitalNonAssocSemiring R] [Fintype m] [Fintype n]
  {A : Matrix (i ⊕ j) (m ⊕ n) R} {B : Matrix (m ⊕ n) (p ⊕ q) R}

theorem toBlocks₂₁_mul_zero (hA : A.toBlocks₂₁ = 0) (hB : B.toBlocks₂₁ = 0) :
    (A * B).toBlocks₂₁ = 0 := by
  rw [toBlocks₂₁_mul, hA, hB, Matrix.zero_mul, Matrix.mul_zero, add_zero]

theorem toBlocks₂₂_mul_upper (h : A.toBlocks₂₁ = 0) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [toBlocks₂₂_mul, h, Matrix.zero_mul, zero_add]

theorem toBlocks₁₁_mul_upper (h : B.toBlocks₂₁ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  rw [toBlocks₁₁_mul, h, Matrix.mul_zero, add_zero]

theorem toBlocks₁₂_mul_zero (hA : A.toBlocks₁₂ = 0) (hB : B.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₂ = 0 := by
  rw [toBlocks₁₂_mul, hA, hB, Matrix.zero_mul, Matrix.mul_zero, add_zero]

theorem toBlocks₁₁_mul_lower (h : A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  rw [toBlocks₁₁_mul, h, Matrix.zero_mul, add_zero]

theorem toBlocks₂₂_mul_lower (h : B.toBlocks₁₂ = 0) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [toBlocks₂₂_mul, h, Matrix.mul_zero, zero_add]

theorem mulVec_comp_inl (x : m ⊕ n → R) :
    (A *ᵥ x) ∘ Sum.inl =
      A.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + A.toBlocks₁₂ *ᵥ (x ∘ Sum.inr) := by
  rw [← fromBlocks_toBlocks A, fromBlocks_mulVec]; rfl

theorem mulVec_comp_inl_of_zero (h : A.toBlocks₁₂ = 0) (x : m ⊕ n → R) :
    (A *ᵥ x) ∘ Sum.inl = A.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) := by
  rw [mulVec_comp_inl, h, zero_mulVec, add_zero]

theorem mulVec_elim_left_of_zero (h : A.toBlocks₂₁ = 0) (x : m → R) :
    A *ᵥ Sum.elim x 0 = Sum.elim (A.toBlocks₁₁ *ᵥ x) 0 := by
  rw [← fromBlocks_toBlocks A, fromBlocks_mulVec, h,
      show Sum.elim x (0 : n → R) ∘ Sum.inr = 0 from rfl,
      mulVec_zero, mulVec_zero, zero_mulVec, add_zero, add_zero]
  rfl

theorem mulVec_comp_inr (x : m ⊕ n → R) :
    (A *ᵥ x) ∘ Sum.inr =
      A.toBlocks₂₁ *ᵥ (x ∘ Sum.inl) + A.toBlocks₂₂ *ᵥ (x ∘ Sum.inr) := by
  rw [← fromBlocks_toBlocks A, fromBlocks_mulVec]; rfl

theorem mulVec_comp_inr_of_zero (h : A.toBlocks₂₁ = 0) (x : m ⊕ n → R) :
    (A *ᵥ x) ∘ Sum.inr = A.toBlocks₂₂ *ᵥ (x ∘ Sum.inr) := by
  rw [mulVec_comp_inr, h, zero_mulVec, zero_add]

theorem mulVec_elim_right_of_zero (h : A.toBlocks₁₂ = 0) (x : n → R) :
    A *ᵥ Sum.elim (0 : m → R) x = Sum.elim (0 : i → R) (A.toBlocks₂₂ *ᵥ x) := by
  rw [← fromBlocks_toBlocks A, fromBlocks_mulVec, h,
      show Sum.elim (0 : m → R) x ∘ Sum.inl = 0 from rfl,
      mulVec_zero, mulVec_zero, zero_mulVec, add_zero, zero_add]
  rfl

end Tri

variable [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable (A : GL (m ⊕ n) R)

/-- The top left block of an invertible upper triangular block matrix. -/
def upperGL₁₁ (h : A.val.toBlocks₂₁ = 0) : GL m R :=
  .mkOfMulEqOne A.val.toBlocks₁₁ A⁻¹.val.toBlocks₁₁ (by
    apply mul_eq_one_comm.mpr
    rw [← toBlocks₁₁_mul_upper h, Units.inv_mul, toBlocks₁₁_one])

@[simp] theorem upperGL₁₁_val (h : A.val.toBlocks₂₁ = 0) :
    (upperGL₁₁ A h).val = A.val.toBlocks₁₁ := rfl

@[simp] theorem upperGL₁₁_inv_val (h : A.val.toBlocks₂₁ = 0) :
    (upperGL₁₁ A h)⁻¹.val = A⁻¹.val.toBlocks₁₁ := rfl

/-- The bottom right block of an invertible upper triangular block matrix. -/
def upperGL₂₂ (h : A.val.toBlocks₂₁ = 0) : GL n R :=
  .mkOfMulEqOne A.val.toBlocks₂₂ A⁻¹.val.toBlocks₂₂ (by
    rw [← toBlocks₂₂_mul_upper h, Units.mul_inv, toBlocks₂₂_one])

@[simp] theorem upperGL₂₂_val (h : A.val.toBlocks₂₁ = 0) :
    (upperGL₂₂ A h).val = A.val.toBlocks₂₂ := rfl

@[simp] theorem upperGL₂₂_inv_val (h : A.val.toBlocks₂₁ = 0) :
    (upperGL₂₂ A h)⁻¹.val = A⁻¹.val.toBlocks₂₂ := rfl

/-- The top left block of an invertible lower triangular block matrix. -/
def lowerGL₁₁ (h : A.val.toBlocks₁₂ = 0) : GL m R :=
  .mkOfMulEqOne A.val.toBlocks₁₁ A⁻¹.val.toBlocks₁₁ (by
    rw [← toBlocks₁₁_mul_lower h, Units.mul_inv, toBlocks₁₁_one])

@[simp] theorem lowerGL₁₁_val (h : A.val.toBlocks₁₂ = 0) :
    (lowerGL₁₁ A h).val = A.val.toBlocks₁₁ := rfl

@[simp] theorem lowerGL₁₁_inv_val (h : A.val.toBlocks₁₂ = 0) :
    (lowerGL₁₁ A h)⁻¹.val = A⁻¹.val.toBlocks₁₁ := rfl

/-- The bottom right block of an invertible lower triangular block matrix. -/
def lowerGL₂₂ (h : A.val.toBlocks₁₂ = 0) : GL n R :=
  .mkOfMulEqOne A.val.toBlocks₂₂ A⁻¹.val.toBlocks₂₂ (by
    apply mul_eq_one_comm.mpr
    rw [← toBlocks₂₂_mul_lower h, Units.inv_mul, toBlocks₂₂_one])

@[simp] theorem lowerGL₂₂_val (h : A.val.toBlocks₁₂ = 0) :
    (lowerGL₂₂ A h).val = A.val.toBlocks₂₂ := rfl

@[simp] theorem lowerGL₂₂_inv_val (h : A.val.toBlocks₁₂ = 0) :
    (lowerGL₂₂ A h)⁻¹.val = A⁻¹.val.toBlocks₂₂ := rfl

variable {A}

theorem toBlocks₂₁_units_inv (h : A.val.toBlocks₂₁ = 0) : A⁻¹.val.toBlocks₂₁ = 0 := by
  have e := congrArg toBlocks₂₁ A.mul_inv
  rw [toBlocks₂₁_mul, h, Matrix.zero_mul, zero_add, toBlocks₂₁_one] at e
  change (upperGL₂₂ A h).val * A⁻¹.val.toBlocks₂₁ = 0 at e
  rw [← Matrix.one_mul A⁻¹.val.toBlocks₂₁,
      ← Units.inv_mul (upperGL₂₂ A h), Matrix.mul_assoc, e, Matrix.mul_zero]

theorem toBlocks₂₁_inv {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.toBlocks₂₁ = 0) :
    M⁻¹.toBlocks₂₁ = 0 := by
  by_cases u : IsUnit M.det
  · obtain ⟨A, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr u
    rw [← GeneralLinearGroup.coe_inv]
    exact toBlocks₂₁_units_inv h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ u, toBlocks₂₁_zero]

theorem toBlocks₁₂_units_inv (h : A.val.toBlocks₁₂ = 0) : A⁻¹.val.toBlocks₁₂ = 0 := by
  have e := congrArg toBlocks₁₂ A.mul_inv
  rw [toBlocks₁₂_mul, h, Matrix.zero_mul, add_zero, toBlocks₁₂_one] at e
  change (lowerGL₁₁ A h).val * A⁻¹.val.toBlocks₁₂ = 0 at e
  rw [← Matrix.one_mul A⁻¹.val.toBlocks₁₂,
      ← Units.inv_mul (lowerGL₁₁ A h), Matrix.mul_assoc, e, Matrix.mul_zero]

theorem toBlocks₁₂_inv {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.toBlocks₁₂ = 0) :
    M⁻¹.toBlocks₁₂ = 0 := by
  by_cases u : IsUnit M.det
  · obtain ⟨A, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr u
    rw [← GeneralLinearGroup.coe_inv]
    exact toBlocks₁₂_units_inv h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ u, toBlocks₁₂_zero]

end OAI.NumberTheory.Transcendence
