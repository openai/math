module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A multiplicative section of the log norm

Precompose the log norm on nonzero complex numbers with the complex
exponential and section the resulting rational-linear map.
-/

public section
noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup

open UltrametricAbsoluteValue
variable [HasFullValueGroup]

private theorem exists_splitter :
    ∃ f : ℝ →ₗ[ℚ] ℂ, ∀ x, ν (Complex.exp (f x)) = Real.exp x := by
  have hp (z : ℂ) : 0 < ν (Complex.exp z) := ν.pos (Complex.exp_ne_zero _)
  let q : ℂ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap {
    toFun := fun z => Real.log (ν (Complex.exp z))
    map_zero' := by simp
    map_add' := by
      intro z w
      simp only [Complex.exp_add, map_mul, Real.log_mul (hp z).ne' (hp w).ne']
  }
  have hs (x : ℝ) : ∃ z, q z = x := by
    obtain ⟨a, ha⟩ := HasFullValueGroup.surj x
    have ha' : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact (Real.exp_ne_zero _) ha.symm
    exact ⟨Complex.log a, show Real.log (ν (Complex.exp _)) = x by
      rw [Complex.exp_log ha', ha, Real.log_exp]⟩
  obtain ⟨f, hf⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨f, fun x =>
    (Real.exp_log (hp _)).symm.trans (congrArg Real.exp (DFunLike.congr_fun hf x))⟩

/-- A chosen homomorphic lift of exp through ν. -/
def exp (r : ℝ) : ℂ := Complex.exp (exists_splitter.choose r)

@[simp] theorem ν_exp (r : ℝ) : ν (exp r) = Real.exp r :=
  exists_splitter.choose_spec _

@[simp] theorem exp_zero : exp 0 = 1 := by simp [exp]

@[simp] theorem exp_ne_zero (r : ℝ) : exp r ≠ 0 :=
  Complex.exp_ne_zero _

theorem exp_add (r s : ℝ) : exp (r + s) = exp r * exp s := by simp [exp, Complex.exp_add]

theorem exp_sub (r s : ℝ) : exp (r - s) = exp r / exp s := by simp [exp, Complex.exp_sub]

theorem exp_neg (r : ℝ) : exp (-r) = (exp r)⁻¹ := by simp [exp, Complex.exp_neg]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup
