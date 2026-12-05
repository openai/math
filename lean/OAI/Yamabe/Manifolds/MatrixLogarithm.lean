module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace OAI

/-!
# Local log on a real Banach algebra
-/

public noncomputable section

namespace Yamabe.Manifolds.ExpLog

open NormedSpace Filter
open scoped Topology ContDiff

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem strict_aux :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap 0 :=
  hasStrictFDerivAt_exp_zero (𝕂 := ℝ)

/-- A local logarithm on real Banach algebras. -/
def log : A → A := HasStrictFDerivAt.localInverse _ _ _ strict_aux

theorem log_exp : ∀ᶠ x : A in 𝓝 0, log (exp x) = x :=
  strict_aux.eventually_left_inverse

@[simp] theorem log_one : log (1 : A) = 0 := by
  simpa using (log_exp (A := A)).self_of_nhds

theorem exp_log : ∀ᶠ y : A in 𝓝 1, exp (log y) = y := by
  simpa [log] using (strict_aux (A := A)).eventually_right_inverse

theorem contDiff_exp (n : ℕ∞ω) : ContDiff ℝ n (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt

theorem contDiffAt_log : ContDiffAt ℝ ω log (1 : A) := by
  rw [← exp_zero]
  exact (contDiff_exp ω).contDiffAt.to_localInverse strict_aux.hasFDerivAt (by simp)

end Yamabe.Manifolds.ExpLog

end

end OAI
