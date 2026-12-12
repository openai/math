module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Determinant of a matrix exponential

We use this for the special linear instance of P4 §24.
-/

open Matrix NormedSpace

namespace OAI.NumberTheory.Transcendence.Exponential.Flow.Plane

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator

public lemma differentiable_det : Differentiable 𝕜 (@det n _ _ 𝕜 _) := by
  have h : ∀ i j : n, Differentiable 𝕜 (fun m : Matrix n n 𝕜 => m i j) :=
    fun i j => (entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.differentiable
  change Differentiable 𝕜 (fun m : Matrix n n 𝕜 => det m)
  simp only [det_apply']
  refine Differentiable.fun_sum (fun σ _ => Differentiable.const_mul ?_ _)
  generalize (Finset.univ : Finset n) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ _).mul ih

open Polynomial in
lemma hasDerivAt_det_one_add (A : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => det (1 + t • A)) A.trace 0 := by
  let p := det (1 + (X : Polynomial 𝕜) • A.map C)
  have hp : p.eval = fun t : 𝕜 => det (1 + t • A) := by
    ext t
    simp [p, eval_det, ← smul_eq_mul_diagonal]
  rw [← hp, ← derivative_det_one_add_X_smul]
  exact p.hasDerivAt 0

public lemma fderiv_det_one_apply (A : Matrix n n 𝕜) :
    fderiv 𝕜 det (1 : Matrix n n 𝕜) A = A.trace := by
  have hd : HasDerivAt (fun t : 𝕜 => 1 + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : 𝕜)).smul_const A).const_add 1
  simpa using! ((differentiable_det _).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (hasDerivAt_det_one_add A)

lemma hasDerivAt_det_exp_zero (A : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => det (exp (t • A))) A.trace 0 := by
  rw [← fderiv_det_one_apply]
  simpa using!
    (differentiable_det _).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : 𝕜))

lemma const_add_mul {f : 𝕜 → 𝕜}
    (hf : ∀ x y, f (x + y) = f x * f y) (hd : HasDerivAt f 0 0)
    (x y : 𝕜) : f x = f y := by
  have h t : HasDerivAt f 0 t := by
    have hd' : HasDerivAt f 0 (t - t) := (sub_self t).symm ▸ hd
    simpa only [zero_mul, Function.comp_def, ← hf, sub_add_cancel] using
      (hd'.comp (h := fun x => x - t) t ((hasDerivAt_id' t).sub_const t)).mul_const (f t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x y

public lemma det_exp (A : Matrix n n 𝕜) : det (exp A) = exp A.trace := by
  let f (t : 𝕜) := det (exp (t • A)) * exp (t • -A.trace)
  have hd : HasDerivAt f 0 0 := by
    simpa [f] using! (hasDerivAt_det_exp_zero A).mul
      (hasDerivAt_exp_smul_const (-A.trace) (0 : 𝕜))
  have ha (s t : 𝕜) : f (s + t) = f s * f t := by
    dsimp only [f]
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
      det_mul, add_smul, exp_add, mul_mul_mul_comm]
  have h := congrArg (· * exp A.trace) (const_add_mul ha hd 1 0)
  simpa [f, mul_assoc, ← exp_add] using h

public lemma real_det_exp (A : Matrix n n ℝ) : det (exp A) = Real.exp A.trace := by
  rw [det_exp, Real.exp_eq_exp_ℝ]

public lemma complex_det_exp (A : Matrix n n ℂ) : det (exp A) = Complex.exp A.trace := by
  rw [det_exp, Complex.exp_eq_exp_ℂ]

end OAI.NumberTheory.Transcendence.Exponential.Flow.Plane
