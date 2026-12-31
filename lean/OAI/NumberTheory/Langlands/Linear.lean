module

public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Matrix.BlockTriangular.Upper
import OAI.NumberTheory.Langlands.LinearMap.Triangular
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Data.Prod.Lex

/-!
# Spectral mapping, tensor products

Eigenvalues as multisets with algebraic multiplicity (`.charpoly.roots`).
-/

public section

open OAI.NumberTheory.Langlands Extensions

open Polynomial

lemma OAI.NumberTheory.Langlands.Extensions.Multiset.tensor_map_map {α β R : Type*} [Mul R]
    (s : Multiset α) (t : Multiset β) (f : α → R) (g : β → R) :
    (s.map f).tensor (t.map g) = (s ×ˢ t).map (fun x ↦ f x.1 * g x.2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [cons_tensor, ih, Multiset.cons_product]

open scoped Kronecker in
private lemma OAI.NumberTheory.Langlands.upper_kron {R : Type*} [CommRing R] [IsDomain R]
    {m n : Type*} [LinearOrder m] [LinearOrder n] [Fintype m] [Fintype n]
    {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) :
    (A ⊗ₖ B).charpoly =
      ((A.charpoly.roots.tensor B.charpoly.roots).map (X - C ·)).prod := by
  rw [hA.roots_charpoly, hB.roots_charpoly, Multiset.tensor_map_map,
    ← Finset.product_val, Finset.univ_product_univ, Multiset.map_map]
  refine @Matrix.charpoly_of_isUpperTriangular _ _ _ _ _
    (inferInstanceAs (LinearOrder (Lex (m × n)))) (A ⊗ₖ B) ?_
  intro i j h
  change A i.1 j.1 * B i.2 j.2 = 0
  rcases (show j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2 from Prod.Lex.lt_iff.mp h) with h | ⟨-, h⟩
  · rw [hA h, zero_mul]
  · rw [hB h, mul_zero]

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap

variable {R : Type*} [Field R] {M N : Type*}
  [AddCommGroup M] [Module R M] [FiniteDimensional R M]
  [AddCommGroup N] [Module R N] [FiniteDimensional R N]
  (f : Module.End R M) (g : Module.End R N)

lemma charpoly_tensor_of_splits (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly =
      ((f.charpoly.roots.tensor g.charpoly.roots).map (X - C ·)).prod := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hf
  obtain ⟨c, hc⟩ := g.exists_basis_upperTriangular hg
  rw [← charpoly_toMatrix _ (b.tensorProduct c), TensorProduct.toMatrix_map,
    upper_kron hb hc, charpoly_toMatrix, charpoly_toMatrix]

lemma roots_charpoly_tensor (hf : f.charpoly.Splits) (hg : g.charpoly.Splits) :
    (TensorProduct.map f g).charpoly.roots = f.charpoly.roots.tensor g.charpoly.roots := by
  rw [charpoly_tensor_of_splits f g hf hg, roots_multiset_prod_X_sub_C]

omit [FiniteDimensional R M] in
lemma toMatrix_aeval {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι R M)
    (p : R[X]) : toMatrix b b (aeval f p) = aeval (toMatrix b b f) p :=
  (aeval_algHom_apply (toMatrixAlgEquiv b) f p).symm

lemma splits_charpoly_aeval (hf : f.charpoly.Splits) (p : R[X]) :
    (aeval f p).charpoly.Splits := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hf
  rw [← charpoly_toMatrix _ b, toMatrix_aeval]
  exact (hb.aeval_block p).splits_charpoly

lemma roots_charpoly_aeval (hf : f.charpoly.Splits) (p : R[X]) :
    (aeval f p).charpoly.roots = f.charpoly.roots.map (fun x ↦ p.eval x) := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hf
  rw [← charpoly_toMatrix _ b, toMatrix_aeval, (hb.aeval_block p).roots_charpoly,
    ← charpoly_toMatrix f b, hb.roots_charpoly, Multiset.map_map]
  exact congrArg (Finset.univ.val.map ·) (funext (hb.aeval_apply_diag p))

lemma roots_charpoly_pow (hf : f.charpoly.Splits) (n : ℕ) :
    (f ^ n).charpoly.roots = f.charpoly.roots.map (· ^ n) := by
  simpa using roots_charpoly_aeval f hf (X ^ n)

lemma roots_charpoly_smul (hf : f.charpoly.Splits) (a : R) :
    (a • f).charpoly.roots = f.charpoly.roots.map (a * ·) := by
  have e : a • f = aeval f (C a * (X : R[X])) := by
    rw [map_mul, aeval_C, aeval_X]
    exact Algebra.smul_def a f
  rw [e, roots_charpoly_aeval f hf]
  simp only [eval_mul, eval_C, eval_X]

lemma roots_charpoly_of_mul_eq_one (hf : f.charpoly.Splits)
    (g : Module.End R M) (h : f * g = 1) :
    g.charpoly.roots = f.charpoly.roots.map (·⁻¹) := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hf
  have h' : toMatrix b b f * toMatrix b b g = 1 := by rw [← toMatrix_mul, h, toMatrix_one]
  have hc := hb.of_mul_eq_one h'
  rw [← charpoly_toMatrix g b, ← charpoly_toMatrix f b,
    hb.roots_charpoly, hc.roots_charpoly, Multiset.map_map]
  congr 1
  ext i
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← hb.mul_apply_diag hc, h', Matrix.one_apply_eq]

end OAI.NumberTheory.Langlands.LinearMap
