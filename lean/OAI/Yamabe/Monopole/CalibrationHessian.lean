module

public import OAI.Yamabe.Monopole.HessianAtRegularOrbit
public import OAI.Yamabe.Monopole.OrbitGrade
import OAI.Yamabe.Monopole.QuadraticFormTransport

namespace OAI

/-!
# Calibration: Hessian estimates

At each equality model, the grading potential has positive transverse
quadratic part after moment penalties. Singular models require the
moment *length* on the stabilizer, giving a hyperkähler quadratic
constraint (`orbit_hessian`).

At the regular model, a sharper estimate controls the quadratic primitive.
The complex orbit tangent is Lagrangian, and the complex linearization
is bounded below on its orthogonal (`regA_bound`). `regA` is twice normal
projection. In `regA_symm` we identify a symmetric bilinear form prescribing
the second jet of Φ of the manuscript.

Implementation uses explicit, small rational certificates for positivity
of quadratic forms.
-/

noncomputable section
namespace Yamabe.Monopole.Calibration

open Spinor
open scoped RealInnerProductSpace

public theorem orbit_hessian (i : CalibratedOrbit) (ξ : Spinor)
    (hn : ∀ T, ⟪act T i.v, ξ⟫ = 0) :
    let d : DualityComponents GaugeAlgebra := (2:ℝ) • momentB i.v ξ
    3 * ‖ξ‖^2 ≤
      2 * (⟪moment ξ 0, i.grade⟫ - ‖ξ‖^2) +
      ‖GaugeAlgebra.partB (d 0)‖^2 +
      256 * (‖GaugeAlgebra.partH (d 0)‖^2 + ‖DualityComponents.crossPart d‖^2) +
      8 * Real.sqrt (∑ k, ⟪moment ξ k, i.stab⟫^2) :=
  Hessian.hessian i ξ hn

public theorem dn_zero (ξ : Spinor) :
    dn ξ = 0 ↔ ∀ T, omega ξ (act T CalibratedOrbit.regularOrbit.v) = 0 :=
  Hessian.dn_ker ξ

public theorem regA_smul (z : ℂ) (ξ : Spinor) :
    regA (z • ξ) = z • regA ξ :=
  Hessian.r_smul z ξ

public theorem regA_act (T : GaugeAlgebra) :
    regA (act T CalibratedOrbit.regularOrbit.v) = 0 :=
  Hessian.r_act T

public theorem regA_symm (ξ ζ : Spinor) :
    omega (ξ - regA ξ) ζ = omega (ζ - regA ζ) ξ :=
  Hessian.r_symm ξ ζ

public theorem regA_isom (g : Spinor →L[ℝ] Spinor) (hg : Isometry g)
    (h : ∀ ξ, dn (g ξ) = 0 ↔ dn ξ = 0) (ξ : Spinor) :
    regA (g ξ) = g (regA ξ) :=
  Hessian.r_isom g hg h ξ

public theorem regA_bound (ξ : Spinor) :
    ‖regA ξ‖^2 ≤ 1.1 * ‖DualityComponents.partB (dn ξ)‖^2 + 300 * ‖DualityComponents.partH (dn ξ)‖^2 :=
  Hessian.r_bound ξ

end Yamabe.Monopole.Calibration

end

end OAI
