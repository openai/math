module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Manifolds.Tube.Identification
public import OAI.Yamabe.TorusCap.DiskBundle.Basic

/-! Two oriented four-manifolds obtained by filling the same torus boundary. -/

@[expose] public section

noncomputable section

namespace OAI.Yamabe

open Manifolds TorusCap

/-- Each filling glues the exterior to the disk bundle at the prescribed slope.
`PairedFillings.Compatible` imposes the collar and orientation conditions. -/
structure PairedFillings where
  exterior : MeasuredManifold.{0} (Rn 4)
  filling : Slope → MeasuredManifold.{0} (Rn 4)
  exteriorOrientation : Orientation exterior
  orientation : ∀ p, Orientation (filling p)
  exteriorCollar : Tube exterior Tor3
  glue (p : Slope) : Glue exterior DiskBundle (filling p) Tor3
  compact_exterior : CompactSpace exterior
  connected_exterior : ConnectedSpace exterior
  boundary_charts : HasBoundaryCharts exterior ⊤
  compact (p : Slope) : CompactSpace (filling p)
  connected (p : Slope) : ConnectedSpace (filling p)
  boundaryless (p : Slope) : Boundaryless (filling p)

attribute [instance] PairedFillings.compact_exterior PairedFillings.connected_exterior
  PairedFillings.boundary_charts PairedFillings.compact PairedFillings.connected PairedFillings.boundaryless

end OAI.Yamabe
