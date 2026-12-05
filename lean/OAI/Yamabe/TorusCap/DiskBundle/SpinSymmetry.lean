module
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.TorusCap.DiskBundle.Basic
public import OAI.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- Reference stabilizer gauge extended over the whole cap. -/
def sym (t : TorusAngles) (k : GaugeGroup) : DiskBundle → SpinGaugeGroup :=
  fun x => SpinGaugeGroup.gauge (axialSymmetry t k (firstAngle x))

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
