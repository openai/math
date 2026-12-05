module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OAI

/-!
Logarithm near (1) in a real Banach algebra, inverse to Mathlib's
exponential.
-/

noncomputable section

open NormedSpace Filter
open scoped Topology ContDiff

namespace Yamabe.Manifolds.Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem exp_strict :
    HasStrictFDerivAt exp ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 :=
  hasStrictFDerivAt_exp_zero

public def log : A → A :=
  HasStrictFDerivAt.localInverse exp _ 0 exp_strict

public theorem eventually_log_exp : ∀ᶠ x : A in 𝓝 0, log (exp x) = x :=
  exp_strict.eventually_left_inverse

public theorem eventually_exp_log : ∀ᶠ x : A in 𝓝 1, exp (log x) = x := by
  rw [← exp_zero]
  exact exp_strict.eventually_right_inverse

public theorem log_cda : ContDiffAt ℝ ⊤ log (1 : A) := by
  rw [← exp_zero]
  exact (exp_analytic (0 : A)).contDiffAt.to_localInverse exp_strict.hasFDerivAt (by simp)

public theorem log_fda : HasFDerivAt log (1 : A →L[ℝ] A) (1 : A) := by
  rw [← show exp (0 : A) = 1 from exp_zero]
  exact (exp_strict (A := A)).to_localInverse.hasFDerivAt

public theorem exp_cd : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt

public theorem log_one : log (1 : A) = 0 := by
  rw [← show exp (0 : A) = 1 from exp_zero]
  exact eventually_log_exp.self_of_nhds

public theorem log_tendsto : Tendsto log (𝓝 (1 : A)) (𝓝 0) := by
  simpa only [log_one] using (log_cda (A := A)).continuousAt.tendsto

public theorem exp_scale (s t : ℝ) (x : A) :
    exp ((s+t) • x) = exp (s • x) * exp (t • x) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [add_smul, exp_add_of_commute]
  exact ((Commute.refl x).smul_left s).smul_right t

public theorem mul_inv_exp (x : A) : exp x * exp (-x) = 1 := by
  simpa using (exp_scale 1 (-1) x).symm

public theorem eventually_log_unitary [StarRing A] [ContinuousStar A] :
    ∀ᶠ x : A in 𝓝 1, x ∈ unitary A → log x ∈ skewAdjoint A := by
  have ts : Tendsto (fun x : A ↦ star (log x)) (𝓝 1) (𝓝 0) := by
    simpa only [star_zero] using (log_tendsto (A := A)).star
  have tn : Tendsto (fun x : A ↦ -log x) (𝓝 1) (𝓝 0) := by
    simpa only [neg_zero] using (log_tendsto (A := A)).neg
  filter_upwards [ts.eventually eventually_log_exp, tn.eventually eventually_log_exp,
                  eventually_exp_log] with x hs hn hx h
  rw [skewAdjoint.mem_iff, ←hs, ←hn, ←star_exp, hx]
  congr 1
  exact left_inv_eq_right_inv h.1 (by simpa only [hx] using mul_inv_exp (log x))

@[expose] public def expUnit (x : A) : Aˣ :=
  ⟨exp x, exp (-x), mul_inv_exp x, by simpa using mul_inv_exp (-x)⟩

public theorem val_expUnit (x : A) : (expUnit x : A) = exp x := rfl

end Yamabe.Manifolds.Banach

end

end OAI
