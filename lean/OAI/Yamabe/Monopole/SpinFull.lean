module

public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Monopole.SpinInfinitesimal
public import OAI.Yamabe.Manifolds.Solder.FrameConnection

namespace OAI

/-! The solder representation of SO(4) is full. -/

public section
namespace Yamabe.Monopole.SO4
open Manifolds

theorem full : OrthogonalAction.FullLieAction SO4 E4 where
  inj := injective_gl_dLie
  surj := surj_gl_dLie

end Yamabe.Monopole.SO4

end

end OAI
