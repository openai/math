module

public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinSD
public import OAI.Yamabe.Monopole.SpinorScalar
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-! The calibration data specify self-dual curvature, a correction to the complex symplectic potential and an auxiliary one-form. The bounds depend on a weight and an error tolerance. -/

namespace OAI

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Monopole.Calibration

/-- Raw function data of a calibration. Use parameters:
* `t : ℝ` for prescribed error tolerance exp(−t);
* `h : ℝ`, `low ≤ h`, the weight;
* `L : ℝ` a bound for h.
-/
structure Coefficients where
  /-- Curvature prescription at t, h. -/
  prescription : ℝ → ℝ → Spinor → DualityComponents GaugeAlgebra
  /-- Function used to adjust the complex symplectic potential. -/
  potentialCorrection : Spinor → ℂ
  /-- One-form used in an auxiliary identity. -/
  auxiliaryForm : Spinor → Spinor →L[ℝ] ℝ
  /-- Lower bound for h. -/
  lowerThreshold : ℝ
  /-- Estimate constant depending on L. -/
  estimateConstant : ℝ → ℝ

instance : Nonempty Coefficients := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- `Spinor.omega` as a real bilinear form. -/
def omegaR : Spinor →L[ℝ] Spinor →L[ℝ] ℂ :=
  Spinor.omega.bilinearRestrictScalars ℝ

theorem omegaR_apply (v u : Spinor) : omegaR v u = Spinor.omega v u := rfl

/-- Twice a potential for the complex symplectic form on Spinor, adjusted
to vanish along the calibrated orbits. -/
def Coefficients.adjustedPotential (k : Coefficients) (v : Spinor) : Spinor →L[ℝ] ℂ :=
  omegaR v - fderiv ℝ k.potentialCorrection v

theorem Coefficients.tau_apply (k : Coefficients) (v u : Spinor) :
    k.adjustedPotential v u = Spinor.omega v u - fderiv ℝ k.potentialCorrection v u := rfl

end Yamabe.Monopole.Calibration

end

end OAI
