module
public import OAI.Yamabe.Monopole.TorusLift
public import OAI.Yamabe.Monopole.GaugeQuotients
public import OAI.Yamabe.Manifolds.TorusQuotient

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole

/-- Gauge parallel transport along the axial line. -/
def axialTransport (t : TorusAngles) (s : ℝ) : GaugeGroup :=
  GaugeGroup.proj0 (DiagonalTorus.lift (TorusAngles.diag (s • t)))

/-- Axial stabilizer gauge, if k commutes with period holonomy. -/
def axialSymmetry (t : TorusAngles) (k : GaugeGroup) (a : UnitAddCircle) : GaugeGroup :=
  axialTransport t (circleLog a) * k * (axialTransport t (circleLog a))⁻¹

end Yamabe.TorusCap

end

end

end OAI
