module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Invoice

/-! # View from an active packet -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


def panel (w : Kiosk M) : Peak.Side → Stamp M
  | .X => w.left
  | .Y => w.right

def desk (a : TripLog w x y c j d) (v : Grain M.N) :
    Sheet M.N (active x y j).P.Yaw :=
  (panel w j).sheet _ * v.sheet 0 * (live a).val

abbrev localSheet (a : TripLog w x y c j d) := desk a (lotGrain a.s)
abbrev bareSheet (a : TripLog w x y c j d) := desk a (bud a.s)

def crate (a : TripLog w x y c j d) :
    Tape M (localSheet a).box (packet a).box :=
  match j with
  | .X => cube true (staticSlot a.s).box w.left.batch (bud a.s) (live a).val.box
  | .Y => cube false (staticSlot a.s).box w.right.batch (bud a.s) (live a).val.box

def pick (a b : TripLog w x y c j d)
    (v : Shoot M (lotGrain a.s) (lotGrain b.s))
    (f : Run a b) : Tape M (localSheet a).box (localSheet b).box :=
  ((v.mx.wl (panel w j).batch).wr (live a).val.box |>.seq
    (f.wl ((panel w j).batch.mul (lotGrain b.s).box))).tape w.mask

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
