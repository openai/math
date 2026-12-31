module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Upper triangular matrices

Spectral mapping in an upper triangular basis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Matrix.BlockTriangular
open _root_.Matrix
open scoped _root_.Matrix.BlockTriangular

open Polynomial

variable {R : Type*} [CommRing R] {n : Type*} [LinearOrder n] [Fintype n]
  {A B : Matrix n n R}

lemma mul_apply_diag (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ h
  rcases lt_or_gt_of_ne h with h | h
  · rw [hA h, zero_mul]
  · rw [hB h, mul_zero]

/-- Evaluation on a diagonal entry is an algebra hom on upper triangular matrices. -/
def entryDiagHom (i : n) : (blockTriangularSubalgebra R R (id : n → n)) →ₐ[R] R where
  toFun a := a.val i i
  map_one' := one_apply_eq _
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_apply_diag a.prop b.prop i
  commutes' r := by
    change (algebraMap R (Matrix n n R) r) i i = r
    simp [algebraMap_matrix_apply]

lemma aeval_block (hA : A.BlockTriangular id) (p : R[X]) :
    (aeval A p).BlockTriangular id := by
  let S := blockTriangularSubalgebra R R (id : n → n)
  change (aeval (S.val ⟨A, hA⟩) p).BlockTriangular id
  rw [aeval_algHom_apply]
  exact (aeval (⟨A, hA⟩ : S) p).prop

lemma aeval_apply_diag (hA : A.BlockTriangular id) (p : R[X]) (i : n) :
    (aeval A p) i i = p.eval (A i i) := by
  let S := blockTriangularSubalgebra R R (id : n → n)
  change (aeval (S.val ⟨A, hA⟩) p) i i = _
  rw [aeval_algHom_apply]
  change entryDiagHom i (aeval ⟨A, hA⟩ p) = _
  rw [← aeval_algHom_apply]
  rfl

lemma of_mul_eq_one (hA : A.BlockTriangular id) (h : A * B = 1) : B.BlockTriangular id := by
  let := (IsUnit.of_mul_eq_one B h).invertible
  rw [← inv_eq_right_inv h]
  exact blockTriangular_inv_of_blockTriangular hA

lemma splits_charpoly (hA : A.BlockTriangular id) : A.charpoly.Splits := by
  rw [charpoly_of_isUpperTriangular A hA]
  exact .prod fun i _ ↦ .X_sub_C _

lemma roots_charpoly [IsDomain R] (hA : A.BlockTriangular id) :
    A.charpoly.roots = Finset.univ.val.map (fun i ↦ A i i) := by
  rw [charpoly_of_isUpperTriangular A hA,
    ← roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i ↦ A i i)), Multiset.map_map]
  rfl

end OAI.NumberTheory.Langlands.Matrix.BlockTriangular
