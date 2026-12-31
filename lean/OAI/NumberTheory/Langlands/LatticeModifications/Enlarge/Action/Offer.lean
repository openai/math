module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.API
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Pour

/-!
# Actor interface for enlargements

Assembly at actual choices. Work at a Case (quotas indicated there).

* `Ready`: credentials, including for the Window expansion,
  action and Pours.
* `Offer`: make actual choices (such as which player implements
  the action, and the posting). Includes a distinguished arrival;
  use it to get comparisons through that action.
* The choices here are not per Bare; you can e.g. step in with
  Bare at wider settings and use Pours through the same arrival.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Action

open DG StageRight StageRightRaw Window
open Pair Illum Exchange.Borealis PIT Supply FullTest Lab Licence

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [Db.Law]

/-- Credentials at one Case. -/
structure Ready (c : StageRightRaw.Case) (m : Seal.Mode) (d : ℕ → ℕ) : Prop where
  empty : c.π (fun _ => ∅)
  raw : c.Result
  offers : StageRight.Offers c.R.stock
  warrants : Window.Warrants c.P d c.π
  start : Nonempty (c.rig.Start c.F.cone m)
  go (s : c.rig.Start c.F.cone m) {z} (k : Key z) : ∃ P : Player s k, P.Act
  pours {e : c.P.Extension} (cert : e.Certified) (z : c.P.Sibling m e)
      (p : Posted c.stamp c.F.cone m (c.P.A.sec m) z.seeds)
      {wide} {spool : Spool c.f c.U}
      (x : Bare spool c.F c.m m wide) :
      E1.Pours x c.π d p

variable {c : StageRightRaw.Case} {m : Seal.Mode}

theorem Ready.valid {d} (r : Ready c m d) : c.P.Valid := r.warrants.valid

/-- Basis choices with actor. -/
structure Offer (c : StageRightRaw.Case) (m : Seal.Mode) where
  d : ℕ → ℕ
  ready : Ready c m d
  e : c.P.Extension
  cert : e.Certified
  full : Bonus.Port.Extension.Full c.P e d
  sibling : c.P.Sibling m e
  posted : Posted c.stamp c.F.cone m (c.P.A.sec m) sibling.seeds
  pin : posted.Pin
  start : c.rig.Start c.F.cone m
  zoom : c.R.stock.A.Zoom (len (c.f.A c.U))
  key : Key zoom
  player : Player start key
  act : player.Act

namespace Offer
variable (o : Offer c m)

theorem expansion : Window.Expansion c.P o.d c.π o.sibling c.boosts :=
  o.ready.warrants.expand o.cert _ _

/-- This arrival uses:
* the annual match, the chosen pin;
* paid readings at the coin mint;
* the watch for this actor's start.
-/
abbrev arrival [CanvasLaw] : E1.Arrival (c.F.degrees o.d) o.posted :=
  E1.Arrival.ofGauge
    o.expansion.receipt.profit.lease.1 (o.ready.warrants.good _)
    (c.matching o.ready.valid) o.pin o.ready.raw.good.scale o.start

theorem pours {wide} {spool : Spool c.f c.U}
    (x : Bare spool c.F c.m m wide) :
    E1.Pours x c.π o.d o.posted :=
  o.ready.pours o.cert _ _ _

end Offer

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Action
