module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Sunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass

/-!
# Bookkeeper interface: cash prerequisite for Rees

Beyond a ready Kiosk, Peak appointment and numerical guarantee:
* Chamber-level additions: tiny visibility lift and price match;
  a spare wharf role and common scale.
* Station-level yearly awards/quoting.
* Application-level: unit satellite;
  paired last marker; raw X wage prescription witnessed at positive
  horizontal corners, realized price.

The premise `Guaranteed` and conclusion `Cash` concern the same
`Award`. No new award constants here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny
set_option autoImplicit false

open Supply PIT Peak Wall Filter Topology

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B}

open Rees

def rate (q : Award x y) (a : ℚ) : ℝ := q.amount * (a:ℝ)^q.K.d

/-- On a kiosk in addition to readiness and siblinghood. -/
structure ClearCase (w : Kiosk B) (x y : Pod S B) (z : Stamp B)
    (sat : ℚ) : Prop where
  pure_y : w.satellite.width = sat • step y
  unit : PIT.rank B y.wharf.st.U w.satellite.box = 1
  left (i) : (w.left.mark i).word = (Slots.markers z.mark x.F.slots i).word
  right (i) : (w.right.mark i).word = (Slots.markers z.mark y.F.slots i).word

variable {U : Lamps B}

abbrev passage (P : v.Envelope U) : High v :=
  P.spectrum.lease Arena.Envelope.selection v.st

class Kit : Prop where
  cash {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
      {x y : Pod S B} {v : Arena S B}
      [Serre.Available.{0}] [Probe.PricingAPI] {U : Lamps B}
      {D : Duplex U x.P.Yaw} {P : v.Envelope U} {p : Duo x y v}
      {w : Kiosk B} {q : Award x y} {z : Stamp B} {sat inp X}
      (h : p.Links P.bids)
      (space : Space x y v)
      (awards : Awards x D P)
      (pos : 0 < q.amount)
      (fuel : Fuel p D P (rate q))
      (guarantee : Guaranteed h q)
      (ready : w.Ready p)
      (sib : w.Sibling (v := v) z)
      (cc : ClearCase w x y z sat)
      (credit : w.Credit (x := x) (y := y) P.bids (passage P) P.reader)
      (sunrise : Sunrise x w ((office x v D).reader x.wharf.st.U) inp X) :
      w.Cash p P.bids P.reader z h q sat inp X

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
