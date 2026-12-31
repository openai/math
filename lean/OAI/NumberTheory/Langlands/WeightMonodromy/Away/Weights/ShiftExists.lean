module

public import Mathlib.Algebra.Polynomial.Roots
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Shift
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.AdjoinRoot
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Taper
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Linear

/-!
# Constructing shift relations

As after thm:R, use the characteristic polynomial of the tensor-squared
companion to annihilate quadratic products. Then employ the tapering
argument.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Extensions

set_option autoImplicit false

open Polynomial Real Finset Module
open scoped Kronecker

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Companion matrix in the power basis. -/
lemma companion (q : ℤ[X]) (hq : q.Monic) (hd : 0 < q.natDegree) :
    ∃ (M : Mat q.natDegree) (z : Fin q.natDegree),
      M.charpoly = q ∧ ∀ m : ℕ, q ∣ X ^ m - ∑ i, (M ^ m) i z • ((X : ℤ[X]) ^ (i : ℕ)) := by
  let b : Basis (Fin q.natDegree) ℤ (AdjoinRoot q) := (AdjoinRoot.powerBasis' hq).basis
  let x := AdjoinRoot.root q
  have hb (i) : b i = x ^ (i : ℕ) := (AdjoinRoot.powerBasis' hq).basis_eq_pow i
  let z : Fin q.natDegree := ⟨0, hd⟩
  let M := Algebra.leftMulMatrix b x
  refine ⟨M, z, ?_, ?_⟩
  · have hdiv : q ∣ M.charpoly := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      apply Algebra.leftMulMatrix_injective b
      rw [map_zero, ← aeval_algHom_apply]
      exact M.aeval_self_charpoly
    exact eq_of_monic_of_dvd_of_natDegree_le hq M.charpoly_monic hdiv
      (by simp [Matrix.charpoly_natDegree_eq_dim])
  · intro m
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X,
      map_sum, sub_eq_zero]
    symm
    have hz : b z = 1 := by simp [hb, z]
    change (∑ i, _) = x ^ m
    refine Eq.trans ?_ (b.sum_repr _)
    refine sum_congr rfl fun i _ => ?_
    unfold M
    rw [map_zsmul, map_pow, aeval_X, hb, ← map_pow, Algebra.leftMulMatrix_eq_repr_mul, hz, mul_one]

variable {r : ℕ}

def tensorPoly (M : Mat r) : ℤ[X] := (M ⊗ₖ M).charpoly

lemma tensorPoly_monic (M : Mat r) : (tensorPoly M).Monic := Matrix.charpoly_monic _

lemma tensorPoly_degree (M : Mat r) : (tensorPoly M).natDegree = r * r := by
  simp [tensorPoly, Matrix.charpoly_natDegree_eq_dim]

lemma tensorPoly_cancel (M : Mat r) (i k z : Fin r) (u : ℕ) :
    ∑ j : Fin (r * r + 1), (tensorPoly M).coeff j *
      ((M ^ (u + j.val)) i z * (M ^ (u + j.val)) k z) = 0 := by
  let A := M ⊗ₖ M
  let p := tensorPoly M
  have pow (m : ℕ) : A ^ m = (M ^ m) ⊗ₖ (M ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]
  have h : aeval A p = 0 := Matrix.aeval_self_charpoly _
  have deg : p.natDegree = _ := tensorPoly_degree M
  rw [p.as_sum_range_C_mul_X_pow, deg, ← Fin.sum_univ_eq_sum_range, map_sum] at h
  have h' := congrArg (A ^ u * ·) h
  simp only [map_mul, aeval_C, ← Algebra.smul_def, map_pow, aeval_X, mul_zero, mul_sum,
    mul_smul_comm, ← pow_add] at h'
  simpa only [pow,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.zero_apply] using congrArg (fun X => X (i, k) (z, z)) h'

lemma kron_roots (A : Matrix (Fin r) (Fin r) ℂ) :
    (A ⊗ₖ A).charpoly.roots = A.charpoly.roots.tensor A.charpoly.roots := by
  let b := Pi.basisFun ℂ (Fin r)
  let f := Matrix.toLin b b A
  have h := LinearMap.roots_charpoly_tensor f f (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  rw [← LinearMap.charpoly_toMatrix _ (b.tensorProduct b), TensorProduct.toMatrix_map,
    ← LinearMap.charpoly_toMatrix f b] at h
  simpa [f] using h

lemma noPair (M : Mat r) {E : ℝ}
    (bad : ¬ ∃ z z' : ℂ, aeval z M.charpoly = 0 ∧ aeval z' M.charpoly = 0 ∧ z * z' = E) :
    (∑ j : Fin (r * r + 1), ((tensorPoly M).coeff j : ℝ) * E ^ j.val) ≠ 0 := by
  intro h
  let f := algebraMap ℤ ℂ
  have hh : (E : ℂ) ∈ ((tensorPoly M).map f).roots := by
    rw [mem_roots ((tensorPoly_monic M).map f).ne_zero, IsRoot.def, eval_map_algebraMap]
    rw [(tensorPoly M).as_sum_range_C_mul_X_pow, tensorPoly_degree,
      ← Fin.sum_univ_eq_sum_range, map_sum]
    simpa using congrArg Complex.ofReal h
  have he : (M ⊗ₖ M).map f = M.map f ⊗ₖ M.map f := by
    ext i j : 1; exact map_mul f _ _
  rw [tensorPoly, ← Matrix.charpoly_map, he, kron_roots, Matrix.charpoly_map,
    Multiset.mem_tensor] at hh
  simp only [mem_roots ((M.charpoly_monic).map f).ne_zero, IsRoot.def] at hh
  obtain ⟨z, hz, z', hz', he'⟩ := hh
  rw [eval_map_algebraMap] at hz hz'
  exact bad ⟨z, z', hz, hz', he'⟩

public theorem detecting_shift (q : ℤ[X]) (mq : q.Monic)
    {E A : ℝ} (hE : 0 < E) (hA : 0 < A)
    (bad : ¬ ∃ z z' : ℂ, aeval z q = 0 ∧ aeval z' q = 0 ∧ z * z' = E) :
    ∃ (d r : ℕ) (c : Fin (d+1)) (s : Shift d r) (D : ℝ),
      0 < D ∧ s.Compatible q ∧ s.Detects c E A D := by
  rcases Nat.eq_zero_or_pos q.natDegree with hn|hn
  · let s : Shift 0 0 := ⟨0, 1, fun i => i.elim0⟩
    refine ⟨0, 0, 0, s, A, hA, ?_, fun b hb hl => ?_⟩
    · rw [mq.natDegree_eq_zero.mp hn]
      exact fun _ => one_dvd _
    · simpa [s] using And.intro hl (hb 0).2

  obtain ⟨M, z, e, recu⟩ := companion q mq hn
  obtain ⟨k, c, w, D, hD, hw, det⟩ :=
    Taper.combine _ hE hA (noPair M (by rwa [e]))
  refine ⟨_, _, c, ⟨fun j i => (M ^ j.val) i z, w, fun i l =>
    hw _ (fun j => tensorPoly_cancel M i l z j)⟩,
    D, hD, fun j => recu _, fun b hb hl => ?_⟩
  exact det _ ⟨⟨fun j => (hb j).1, fun j => (hb j).2⟩, hl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
