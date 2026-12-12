module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Fredholm.ManifoldOrientation
public import OAI.Yamabe.Manifolds.Tube.Identification
public import OAI.Yamabe.TorusCap.DiskBundle.Basic

/-!
A common exterior with torus boundary and its two closed fillings.
-/

@[expose] public section

noncomputable section

namespace OAI.Yamabe

open Manifolds TorusCap

/-- The exterior and its two oriented fillings at the specified family index.
The collar and gluing identities are recorded in `PairedFillings.Compatible`. -/
structure PairedFillings where
  /-- Family index, determining the new slope -/
  index : ℕ
  exterior : MeasuredManifold.{0} (Rn 4)
  filling : FillingSide → MeasuredManifold.{0} (Rn 4)
  exteriorOrientation : Orientation exterior
  orientation : ∀ p, Orientation (filling p)
  exteriorCollar : Tube exterior Tor3
  glue (p : FillingSide) : Glue exterior DiskBundle (filling p) Tor3
  compact_exterior : CompactSpace exterior
  connected_exterior : ConnectedSpace exterior
  boundary_charts : HasBoundaryCharts exterior ⊤
  compact (p : FillingSide) : CompactSpace (filling p)
  connected (p : FillingSide) : ConnectedSpace (filling p)
  boundaryless (p : FillingSide) : Boundaryless (filling p)

attribute [instance] PairedFillings.compact_exterior PairedFillings.connected_exterior PairedFillings.boundary_charts
  PairedFillings.compact PairedFillings.connected PairedFillings.boundaryless

/-- The slope selected by choice of old or new filling. -/
abbrev PairedFillings.slope (a : PairedFillings) (p : FillingSide) : Slope :=
  FillingSide.slope a.index p

end OAI.Yamabe

end

end
