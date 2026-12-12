module

public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation

/-!
Radial coframe: smoothness and orientation.
`sw` is the smoothness criterion away from the core; `sw_flat` is the
complementary one with hypotheses used near the core.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Fredholm Manifolds DiskBundle Filter Set
open scoped Real Topology

structure RadialIdentities : Prop where
  sm_rotCos {n} : Smooth n rotCos
  sm_rotSin {n} : Smooth n rotSin
  sm_rot01 {n} : Smooth n rot01

  sw {X : Type} [TopologicalSpace X] [Space X] {n} {d : X → Radial} {w s x}
    (hw : SmoothWithin n w s x) (hx : 0 < radius (w x))
    (hm : SmoothWithin n (fun y => (d y).mer) s x) (hv : SmoothWithin n (fun y => (d y).vol) s x)
    (hf : SmoothWithin n (fun y => (d y).frame) s x) :
    SmoothWithin n (fun y => (d y).coframeMap (w y)) s x
  sw_flat {X : Type} [TopologicalSpace X] [Space X] {n} {d : X → Radial} {w s x}
    (hw : SmoothWithin n w s x)
    (he : ∀ᶠ y in 𝓝[insert x s] x, (d y).mer = 2 * π * radius (w y) ∧ (d y).vol = 1)
    (hf : SmoothWithin n (fun y => (d y).frame) s x) :
    SmoothWithin n (fun y => (d y).coframeMap (w y)) s x

  std_pos : orientation.Pos (LinearOrientation.coordinateOrientation 4) std
  pos (d : Radial) (w) (h : 0 < d.det (radius w)) :
    orientation.Pos (LinearOrientation.coordinateOrientation 4) (d.coframeMap w)

  sm_ambient {n} (p) : Smooth n (ambient p)
  sm_coframe {n} (p) : Smooth n (coframe p)
  ambient_pos (p w) : (orientAmbient w).Pos (LinearOrientation.coordinateOrientation 4) (ambient p w)
  coframe_pos (p w) : (orient w).Pos (LinearOrientation.coordinateOrientation 4) (coframe p w)

  regular_orientation : Orientation.Regular orient
  regular_ambientOrientation : Orientation.Regular orientAmbient

end Yamabe.TorusCap

end

end OAI
