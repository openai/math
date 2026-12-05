module

public import OAI.Yamabe.Monopole.CalibrationData
public import OAI.Yamabe.Monopole.CalibrationProjection
public import OAI.Yamabe.Monopole.CalibrationTorsion
public import OAI.Yamabe.Monopole.OrbitSets
public import OAI.Yamabe.Monopole.OrbitGrade
public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.SpinorLift
public import OAI.Yamabe.Monopole.GaugeAd
public import OAI.Yamabe.Monopole.DualityRepresentations

namespace OAI

/-!
# Calibration specification

This is the finite-dimensional algebraic input to the defect identity.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.Monopole.Calibration

open Complex (I)
open CalibratedOrbit (regularOrbit)
open scoped RealInnerProductSpace ComplexConjugate ContDiff

/-- The four admissible errors for the calibration inequality: sharply
small in the small-torsion region, controlled by fourth power distance
in the ramp, zero near the regular orbit in the ramp, and cruder for
arbitrary torsion. K is the estimate constant. -/
inductive ErrorBounds (K t h : ℝ) (N : WedgeCoefficients) (v : Spinor) (err : ℝ) : Prop
  | small (hN : ‖N‖ ≤ K⁻¹) (he : Real.exp (-t) * v.distRegularOrbit^2 ≤ err)
  | ramp (hN : Ramp h N) (he : K * v.distRegularOrbit^4 ≤ err)
  | sharp (hN : Ramp h N) (hv : v.distRegularOrbit ≤ K⁻¹) (he : 0 ≤ err)
  | crude (he : K * (1 + ‖v‖^2) * (1 + ‖N‖^2) ≤ err)

namespace Coefficients

/-- Algebraic expression for the divergence in the defect identity
(after adding `2*h*‖Dirac‖²`). -/
@[expose] def source (k : Coefficients) (h : ℝ) (N : WedgeCoefficients) (v : Spinor)
    (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra) : ℝ :=
  kinetic h w - 2 * ‖v‖^2 + 2 * ⟪DualityComponents.up h F, Spinor.moment v⟫ +
    2*h * (∑ i, N i * k.adjustedPotential v (w i)).re

/-- Calibration conditions. Uniform estimates for k.lowerThreshold ≤ h ≤ L,
constant k.estimateConstant L. -/
structure CalibrationConditions (k : Coefficients) : Prop where
  smooth_prescription : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Spinor ↦ k.prescription p.1 p.2.1 p.2.2)
  smooth_phi : ContDiff ℝ ∞ k.potentialCorrection
  smooth_tau : ContDiff ℝ ∞ k.adjustedPotential
  smooth_theta : ContDiff ℝ ∞ k.auxiliaryForm
  prescription_gaugeLift (t h : ℝ) (g : CoveringGaugeGroup) (v : Spinor) :
    k.prescription t h (Spinor.gaugeLift g v) = DualityComponents.mapG (CoveringGaugeGroup.ad g) (k.prescription t h v)
  prescription_phase (t h : ℝ) (z : Circle) (v : Spinor) :
    k.prescription t h ((z : ℂ) • v) = DualityComponents.spin (Sp1.diag z) (k.prescription t h v)
  prescription_j (t h : ℝ) (v : Spinor) :
    k.prescription t h (Spinor.j v) = DualityComponents.spin Sp1.j (k.prescription t h v)
  phi_gaugeLift (g : CoveringGaugeGroup) (v : Spinor) : k.potentialCorrection (Spinor.gaugeLift g v) = k.potentialCorrection v
  phi_phase (z : Circle) (v : Spinor) :
    k.potentialCorrection ((z : ℂ) • v) = (z : ℂ)^2 * k.potentialCorrection v
  phi_j (v : Spinor) : k.potentialCorrection (Spinor.j v) = conj (k.potentialCorrection v)
  tau_gaugeLift (g : CoveringGaugeGroup) (v u : Spinor) :
    k.adjustedPotential (Spinor.gaugeLift g v) (Spinor.gaugeLift g u) = k.adjustedPotential v u
  tau_phase (z : Circle) (v u : Spinor) :
    k.adjustedPotential ((z : ℂ) • v) ((z : ℂ) • u) = (z : ℂ)^2 * k.adjustedPotential v u
  tau_j (v u : Spinor) : k.adjustedPotential (Spinor.j v) (Spinor.j u) = conj (k.adjustedPotential v u)
  theta_gaugeLift (g : CoveringGaugeGroup) (v u : Spinor) :
    k.auxiliaryForm (Spinor.gaugeLift g v) (Spinor.gaugeLift g u) = k.auxiliaryForm v u
  theta_phase (z : Circle) (v u : Spinor) :
    k.auxiliaryForm ((z : ℂ) • v) ((z : ℂ) • u) = k.auxiliaryForm v u
  theta_j (v u : Spinor) : k.auxiliaryForm (Spinor.j v) (Spinor.j u) = -k.auxiliaryForm v u
  prescription_reg (t h : ℝ) : k.prescription t h regularOrbit.v = DualityComponents.single 0 regularOrbit.grade
  two_le_low : 2 ≤ k.lowerThreshold
  one_le_high (L : ℝ) : 1 ≤ k.estimateConstant L
  norm_prescription {h L : ℝ} (hl : k.lowerThreshold ≤ h) (hu : h ≤ L) (t : ℝ) (v : Spinor) :
    ‖k.prescription t h v‖ ≤ k.estimateConstant L * (1 + ‖v‖^2)
  quartic {h L : ℝ} (hl : k.lowerThreshold ≤ h) (hu : h ≤ L) (t : ℝ) (v : Spinor) :
    (k.estimateConstant L)⁻¹ * ‖v‖^4 - k.estimateConstant L ≤ ⟪k.prescription t h v, Spinor.moment v⟫
  defect {h L : ℝ} (hl : k.lowerThreshold ≤ h) (hu : h ≤ L)
      (t : ℝ) (N : WedgeCoefficients) (v : Spinor) (w : Fin 4 → Spinor) (F : DualityComponents GaugeAlgebra)
      {err : ℝ} (he : ErrorBounds (k.estimateConstant L) t h N v err) :
    (k.estimateConstant L)⁻¹ * (v.distCalibratedOrbits^2 + ∑ i, ‖w i‖^2) ≤
      1 + k.source h N v w F - ‖DualityComponents.partB F‖^2 + ‖F - k.prescription t h v‖^2 + err
  secondary {h L : ℝ} (hl : k.lowerThreshold ≤ h) (hu : h ≤ L) (t : ℝ) (v : Spinor) :
    ‖DualityComponents.partH (k.prescription t h v)‖^2 ≤
      2 + 2 * k.auxiliaryForm v (Spinor.act (k.prescription t h v 0) v - I • v) +
      k.estimateConstant L * (1 + ‖v‖^2) * v.distRegularOrbit^2

end Coefficients

/-- A fixed choice of calibration data. See `coefficients_good`. -/
def coefficients : Coefficients := Classical.epsilon Coefficients.CalibrationConditions

theorem coefficients_good_of_exists (h : ∃ k : Coefficients, k.CalibrationConditions) :
    coefficients.CalibrationConditions :=
  Classical.epsilon_spec h

end Yamabe.Monopole.Calibration

end

end OAI
