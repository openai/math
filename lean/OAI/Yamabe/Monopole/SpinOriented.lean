module

public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.OrthogonalAction.OrientationAction

namespace OAI

namespace Yamabe.Monopole.SO4
open Manifolds

public instance : OrthogonalAction.Oriented SO4 E4 := ⟨fun R => SO4.det R⟩

end Yamabe.Monopole.SO4

end OAI
