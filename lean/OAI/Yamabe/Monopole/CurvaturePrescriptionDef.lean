module

public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.SpinGaugeDuality
public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
public import OAI.Yamabe.Monopole.CalibrationData

namespace OAI

/-! The calibrated curvature prescription associated to twisted almost-Kähler geometry. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients prescription at weight h = H q, transported from adapted coordinates. -/
def prescription (k : Calibration.Coefficients) (t H : ℝ) (a : TwistedAlmostKahler E)
    (θ : E →L[ℝ] E4) : Spinor → DualityComponents GaugeAlgebra :=
  Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (a.adapt θ) (k.prescription t (H * a.q))

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
