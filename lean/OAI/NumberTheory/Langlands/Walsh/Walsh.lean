module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rational binary Walsh matrices

The elementary change of basis used in Paper 1 measurements.
Unnormalized (entries ±1), indexed by bitstrings of arbitrary finite shape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Walsh

variable {ι : Type*}

def xor (x y : ι → Bool) : ι → Bool :=
  fun i => x i ^^ y i

def shift (u : ι → Bool) : Equiv.Perm (ι → Bool) where
  toFun x := xor u x
  invFun x := xor u x
  left_inv x := by ext i; simp [xor]
  right_inv x := by ext i; simp [xor]

theorem xor_comm (x y : ι → Bool) : xor x y = xor y x :=
  funext fun _ => Bool.xor_comm ..

theorem xor_eq_zero {x y : ι → Bool} :
    xor x y = (fun _ => false) ↔ x = y := by
  simp [funext_iff, xor]

@[simp] theorem shift_apply (u x : ι → Bool) : shift u x = xor u x := rfl

@[simp] theorem shift_symm (u : ι → Bool) : (shift u).symm = shift u := rfl

def sign (x y : Bool) : ℚ := if x && y then -1 else 1

theorem sign_comm (x y : Bool) : sign x y = sign y x := by
  simp [sign, Bool.and_comm]

theorem sign_xor (x y z : Bool) :
    sign x (y ^^ z) = sign x y * sign x z := by
  cases x <;> cases y <;> cases z <;> simp [sign]

variable [Finite ι]

def chi (x y : ι → Bool) : ℚ :=
  letI := Fintype.ofFinite ι
  ∏ i, sign (x i) (y i)

theorem chi_comm (x y : ι → Bool) : chi x y = chi y x := by
  unfold chi
  simp [sign_comm]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem chi_zero (x : ι → Bool) : chi x (fun _ => false) = 1 := by
  simp [chi, sign]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem zero_chi (x : ι → Bool) : chi (fun _ => false) x = 1 := by
  simp [chi, sign]

set_option backward.isDefEq.respectTransparency.types false in
theorem chi_xor (x y z : ι → Bool) :
    chi x (xor y z) = chi x y * chi x z := by
  simp [chi, xor, sign_xor, Finset.prod_mul_distrib]

theorem xor_chi (x y z : ι → Bool) :
    chi (xor x y) z = chi x z * chi y z := by
  rw [chi_comm, chi_xor, chi_comm z x, chi_comm z y]

theorem chi_self (x y : ι → Bool) : chi x y * chi x y = 1 := by
  rw [← chi_xor, xor_eq_zero.mpr rfl, chi_zero]

theorem exists_neg {x : ι → Bool} (hx : x ≠ fun _ => false) :
    ∃ y, chi x y = -1 := by
  classical
  rw [Ne, funext_iff, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have he : x i = true := by simpa using hi
  use fun j => decide (j = i)
  let := Fintype.ofFinite ι
  change (∏ j, sign (x j) (decide (j = i))) = _
  rw [Finset.prod_eq_single i]
  · simp [he, sign]
  · intro j _ hj; simp [hj, sign]
  · simp

set_option backward.isDefEq.respectTransparency.types false in
theorem sum_chi_eq_zero [Fintype (ι → Bool)] {x : ι → Bool}
    (hx : x ≠ fun _ => false) :
    ∑ y, chi x y = 0 := by
  obtain ⟨u, hu⟩ := exists_neg hx
  apply self_eq_neg.mp
  simpa [chi_xor, hu] using (Equiv.sum_comp (shift u) (chi x)).symm

def matrix (ι : Type*) [Finite ι] : Matrix (ι → Bool) (ι → Bool) ℚ :=
  Matrix.of chi

/-- Inverse Walsh matrix. -/
def inverse (ι : Type*) [Finite ι] : Matrix (ι → Bool) (ι → Bool) ℚ :=
  (Nat.card (ι → Bool) : ℚ)⁻¹ • matrix ι

@[simp] theorem matrix_apply (x y : ι → Bool) : matrix ι x y = chi x y := rfl

@[simp] theorem transpose_matrix : (matrix ι).transpose = matrix ι := by
  ext x y; exact chi_comm y x

variable [Fintype (ι → Bool)] [DecidableEq (ι → Bool)]

set_option backward.isDefEq.respectTransparency.types false in
theorem matrix_mul :
    matrix ι * matrix ι = (Nat.card (ι → Bool) : ℚ) • (1 : Matrix _ _ ℚ) := by
  ext x y
  have e (z : ι → Bool) : chi x z * chi z y = chi (xor x y) z := by
    rw [xor_chi, chi_comm z y]
  simp only [Matrix.mul_apply, matrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e]
  split_ifs with h
  · rw [xor_eq_zero.mpr h]
    simp [Nat.card_eq_fintype_card]
  · rw [sum_chi_eq_zero (xor_eq_zero.not.mpr h), mul_zero]

@[simp] theorem matrix_inverse : matrix ι * inverse ι = 1 := by
  have h : (Nat.card (ι → Bool) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ι → Bool)).ne'
  rw [inverse, Matrix.mul_smul, matrix_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

@[simp] theorem inverse_matrix : inverse ι * matrix ι = 1 := by
  rw [inverse, Matrix.smul_mul, ← Matrix.mul_smul]
  exact matrix_inverse

set_option backward.isDefEq.respectTransparency.types false in
/-- Intertwining a fixed XOR shift with diagonal signs. -/
theorem matrix_shift (u : ι → Bool) :
    matrix ι * Matrix.of (fun x y => if x = shift u y then (1 : ℚ) else 0) =
      Matrix.diagonal (chi u) * matrix ι := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp [chi_xor, chi_comm x u]

end OAI.NumberTheory.Langlands.Walsh
