module

public import OAI.NumberTheory.Transcendence.Shared.SL2Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Semisimple

/-! Twists in P4 `thm:arcs`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix SL2 NormedSpace

lemma SL2.exp_det_one (A : Matrix (Fin 2) (Fin 2) ℝ) (ht : A.trace = 0) :
    (exp A).det = 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have h : SemiconjBy J A (-Aᵀ) := by
    unfold SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
  have := open scoped Matrix.Norms.Operator in h.exp_neg_mul_mul_exp_eq_self
  erw [neg_neg, Matrix.exp_transpose] at this
  replace this := congrArg (fun M => M 0 1) this
  simpa [Matrix.det_fin_two, J, Matrix.mul_apply, Fin.sum_univ_two,
    sub_eq_add_neg, add_comm, mul_comm] using! this

def SL2.traceExp (A : Matrix (Fin 2) (Fin 2) ℝ) (ht : A.trace = 0) : G :=
  ⟨exp A, SL2.exp_det_one A ht⟩

/-- Geodesic time in natural logarithm units as in P4. -/
def SL2.geoExp (t : ℝ) : G := SpecialLinearGroup.diag2 (Real.exp t) (by positivity)

namespace Arcs
variable {ι : Type*}

/-- An allowed generator of a twist. With `realAllowed`, real eigenvalues are allowed
in addition to purely imaginary (the two options cover all traceless real matrices). -/
structure TwistGen (realAllowed : Prop) (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  trace : A.trace = 0
  alg : ∀ i j, IsAlgebraic ℚ (A i j)
  semisimple : Module.End.IsSemisimple A.toLin'
  imag : ¬ realAllowed → ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re = 0

/-- A tuple of twists `exp X_i` as in P4 `thm:arcs`. -/
def Twisted (realAllowed : Prop) (h : ι → G) : Prop :=
  ∃ X : ι → Matrix (Fin 2) (Fin 2) ℝ,
    Function.Injective X ∧ (∀ i, TwistGen realAllowed (X i)) ∧
    ∀ i, (h i).val = NormedSpace.exp (X i)

variable {realAllowed : Prop}

/-- All choices of generators satisfying the assumptions give twists. -/
lemma twisted_traceExp {X : ι → Matrix (Fin 2) (Fin 2) ℝ}
    (hne : Function.Injective X) (hX : ∀ i, TwistGen realAllowed (X i)) :
    Twisted realAllowed (fun i => SL2.traceExp (X i) (hX i).trace) :=
  ⟨X, hne, hX, fun _ => rfl⟩

end Arcs
end OAI.NumberTheory.Transcendence
