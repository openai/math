module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub

/-! # Joint base vault and lane charge -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


open LongBridge
variable [Serre.Available.{0}]
abbrev baseClock (x y : Pod S M) (j : Peak.Side) := (active x y j).wharf.st.U
local notation "clockX" => baseClock x y j
variable {H : Hedge M} {g : Gear d} {o : Office M (active x y j).P.Yaw}

abbrev Cellar (x y : Pod S M) (p : Lamps M) := Bracket x y → Vault p

@[instance_reducible]
def Cellar.base {p : Lamps M} (z : Cellar x y p) (u : UFrame I) :
    Track (Lots (x := x) (y := y)) (till u p).C where
  obj a := (z a).cash u a.box
  map {a b} := (z a).map (z b) u

namespace Hub

abbrev cellarAt (o : Office M (active x y j).P.Yaw) (a : TripLog w x y c j d) :
    Vault o.lamp :=
  o.rate (localSheet a)

variable (w x y c j d o) in
structure Cask (z : Cellar x y o.lamp) : Prop where
  mask : w.mask = o.mask
  pad : 0 ≤ (active x y j).edict.st.pad
  laws : o.Laws (active x y j).edict
  glow (a : TripLog w x y c j d) : Gleams (z (packet a)) clockX (packet a).box
  flint (a : TripLog w x y c j d) : Flint (cellarAt o a) (z (packet a)) clockX (crate a)

end Hub
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
