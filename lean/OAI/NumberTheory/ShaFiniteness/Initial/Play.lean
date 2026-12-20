module
public import OAI.NumberTheory.RankCircuits.Archive.Record
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
public import OAI.NumberTheory.ShaFiniteness.Initial.Venue
public import OAI.NumberTheory.RankCircuits.Square.Curve
public import OAI.NumberTheory.EllipticRank.Desk.History

/-!
# Initial-model input: a realized play

Carries the upstream Gauge history, horizontal Venue splitting, and agreement
of world splittings on slot lattices. See also Setup.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits Square NSA Growth

set_option synthInstance.maxSize 4096

@[internal] def point {I : Obj} (i : I) : IPred I := ★(fun j => j = i)

structure Play extends Setup where
  dock : OAI.NumberTheory.RankCircuits.Square.Dock toSetup.params
  history : History dock.station.toTrial
  venue : Venue d.K dock.station.curve
  match_mask (p : Nat.Primes) (v : FinEmb d.K p) {s m} :
    dock.station.Live s → dock.station.Valid m →
    (venue.panels p).proj v (dock.station.Y s (std p) m) =
      dock.station.fly s (std p) m m (dock.station.mask (point (fin d p v)))

namespace Play
open ScaleSeq
variable (u : Play)

abbrev z := u.dock.station

instance : Pages u.z.toPlates := u.z.pages
instance : PricePage u.z.toPlates := u.z.price_page
instance : u.z.C.Compact := u.z.compact

example : u.z.G.Pocket := inferInstance

end Play
end OAI.NumberTheory.ShaFiniteness.Init
