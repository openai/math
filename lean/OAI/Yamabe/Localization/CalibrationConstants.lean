module

public import OAI.Yamabe.Monopole.CalibrationConditions

namespace OAI

/-! Calibration constants selected from pre-precision bound B. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.HybridGeometry
open Monopole
open Calibration

/-- Amplification applied to the AK weight. -/
def weightFactor (B : ℝ) : ℝ := B * max coefficients.lowerThreshold (8 * B ^ 2)

def maxWeight (B : ℝ) : ℝ := weightFactor B * B

def calibrationBound (B : ℝ) : ℝ := coefficients.estimateConstant (maxWeight B)

/-- Tolerance for torsion and regular-orbit distance. -/
def torsionTolerance (B : ℝ) : ℝ := (calibrationBound B)⁻¹

end Yamabe.Localization.HybridGeometry

end

end OAI
