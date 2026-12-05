module

public import OAI.Yamabe.Monopole.OrbitDefs
public import OAI.Yamabe.Monopole.CalibrationProjection
public import OAI.Yamabe.Monopole.GaugeMoment
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace OAI

/-!
Definitions for the regular quadratic primitive.
-/

noncomputable section
namespace Yamabe.Monopole.Calibration

/-- Complex moment linearization at the regular center. -/
@[expose] public def dn : Spinor →L[ℝ] DualityComponents GaugeAlgebra :=
  DualityComponents.crossPart.comp ((2:ℝ) • Spinor.momentB CalibratedOrbit.regularOrbit.v)

/-- Twice orthogonal projection onto the normal of the complex orbit. -/
@[expose] public def regA : Spinor →L[ℝ] Spinor :=
  (2:ℝ) • dn.kerᗮ.starProjection

end Yamabe.Monopole.Calibration

end

end OAI
