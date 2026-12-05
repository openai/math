module

public import OAI.Yamabe.CountTransfer.FramedEquations
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Clutching.MarkedFilling
public import OAI.Yamabe.Clutching.RelativeCharge

namespace OAI

/-!
# Sector representatives at target charge

The data `e` for an exterior sector are a combined bundle over the exterior,
equipped with a framing across the seam tube. We only need the sectors at the
target relative charge; relative charge uses the exterior orientation and the
standard hexagonal collar framing. This file introduces `Sector`, this
admissibility predicate, for use at a fixed surgery stage.

Analogously closed data `B` (combined bundle) and `v` (cap trivialization) are
a `Mark` if globally admissible and smooth, regardless of any exterior sector.
-/

@[expose] public section
noncomputable section

namespace Yamabe.CountTransfer
open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

/-- Valid exterior sector. -/
structure Sector (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) : Prop
    extends MarkedFillings.SectorBundle s.exteriorCollar s.exteriorBundle e where
  charge : MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation e = target

/-- Valid marking on a closed combined structure at target charge. -/
structure Mark (s : CountTransfer) (p : Slope) (B : Bundle (s.filling p) SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup) : Prop
    extends MarkedFillings.ClosedBundle (s.rotationBundle p).bundle B where
  charge : charge (s.orientation p) B.adjointGaugeBundle = target
  isMark : MarkedFillings.IsMark (s.glue p).right (s.capGauge p) B v

end Yamabe.CountTransfer

end

end

end OAI
