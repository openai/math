module

public import OAI.Yamabe.CountTransfer.FramedEquations
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap TorusCap.Boundary.TemporalGauge

/-- Exterior guard at axial test (`θ` boundary reference parameter). -/
def ExteriorBounds (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) (ρ : ℝ)
    (θ : TorusAngles) (x : Configuration s.exterior) : Prop :=
  s.clamp e.bundle x < 0 ∧ tubeSize s.exteriorCollar e θ x < ρ

/-- Guard in transmission problem. -/
def TransmissionBounds (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup)
    (ρ : ℝ) (p : Slope) (φ : TorusAngles)
    (x : Configuration s.exterior) (y : Configuration DiskBundle) : Prop :=
  ExteriorBounds s e ρ φ x ∧ tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ y < ρ

end Yamabe.Localization.Seam

end

end

end OAI
