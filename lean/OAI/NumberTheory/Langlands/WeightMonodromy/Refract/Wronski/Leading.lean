module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Leading terms for a Wronskian determinant (two:p:rank)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

open Polynomial

variable {K : Type} [Field K]

private theorem coeff_prod {I : Type} (f : I → K[X]) (d : I → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) (s : Finset I) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have bd : (∏ k ∈ s, f k).natDegree ≤ ∑ k ∈ s, d k :=
      (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun k _ => h k))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) bd, ih]

/-- Leading terms of determinant with columnwise degree bounds. -/
theorem leading {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I K[X]) (d : I → ℕ) (h : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.natDegree ≤ ∑ j, d j ∧
    M.det.coeff (∑ j, d j) = (of fun i j => (M i j).coeff (d j)).det := by
  rw [det_apply]
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ (fun _ _ => (natDegree_smul_le _ _).trans
      ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => h _ _)))
  · rw [finsetSum_coeff, det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coeff_smul, coeff_prod _ d (fun i => h (σ i) i)]
    rfl

/-- Nonsingularity of a matrix of binomial coefficients. -/
theorem det_choose [CharZero K] {b : ℕ} (e : Fin b → ℕ) (he : Function.Injective e) :
    (of fun i j : Fin b => ((e j).choose i.val : K)).det ≠ 0 := by
  let A := of fun i j : Fin b => ((e j).choose i.val : K)
  let D := diagonal fun i : Fin b => (i.val.factorial : K)
  let v := fun i => (e i : K)
  have hv : (vandermonde v).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr ((Nat.cast_injective (R := K)).comp he)
  -- After multiplying rows by factorials: evaluations of monic polynomials.
  have eq : (of fun i j : Fin b => (descPochhammer K j.val).eval (v i)) = (D * A)ᵀ := by
    ext i j
    simp only [of_apply, v, D, A, transpose_apply, diagonal_mul,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde v
        (fun i => descPochhammer K i.val)
        (fun _ => descPochhammer_natDegree ..)
        (fun _ => monic_descPochhammer ..),
      eq, det_transpose, det_mul] at hv
  exact right_ne_zero_of_mul hv

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
