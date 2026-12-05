module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Orientation.Standard

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.TorusCap.DiskBundle

open Fredholm Manifolds

/-- Negative product orientation, from the fixed negative frame std. -/
def orientation : LinearOrientation Vec :=
    (LinearOrientation.cmap std.toContinuousLinearMap).symm (LinearOrientation.coordinateOrientation 4)

def orient : Orientation DiskBundle := fun _ => orientation

def orientAmbient : Orientation (ℂ × CoreTorus) := fun _ => orientation

end Yamabe.TorusCap.DiskBundle

end

end OAI
