module

public import OAI.Yamabe.TorusCap.Hexagonal.Frame
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Monopole.SpinAxes

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.TorusCap.Hexagonal

open Fredholm Manifolds Monopole
open scoped Yamabe.NormedInstances

structure GeometryIdentities : Prop where
  frame_pos (z) : ((Orientation.prod Orientation.real threeTorusOrientation) z).Pos (LinearOrientation.coordinateOrientation 4) (frame z)
  orient : Solder.orient frame = Orientation.prod Orientation.real threeTorusOrientation
  goodVB {n} : Solder.Regular 1 n frame
  good {n} : (1 : Bundle _ SO4).SmoothSolder n frame
  metric {n} : Riemannian.SmoothMetric n (Solder.metric frame)
  vector (z) : Solder.frame frame z = col

  riem_lc : Riemannian.leviCivita (Solder.metric frame) = 0
  lc : Solder.leviCivita (1 : Bundle _ SO4) frame = 0
  curvature (z) : Riemannian.curvature (Solder.metric frame) z = 0
  scalar (z) : Riemannian.scalar (Solder.metric frame) z = 0

end Yamabe.TorusCap.Hexagonal

end

end OAI
