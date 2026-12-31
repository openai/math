module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Kit

/-!
# Context and tickets

Large contexts for the rest of the comparison:

* Opera: common assumptions static down to tiny aperture.
* Ticket: a single aperture; annual prefix, offer and its flare.
  We will eventually admit every small positive aperture. Auxiliary
  choices are not canonical, and it is simpler to do the analytic
  bookkeeping at this filter of tickets over apertures than to
  invent unused fallback values.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}

structure Opera (x y : Pod S B) (v : Arena S B) (U : Lamps B) (w : Kiosk B) where
  D : Duplex U x.P.Yaw
  P : v.Envelope U
  p : Duo x y v
  z : Stamp B
  k : ℚ → ℝ
  sat : ℚ
  L : ℚ
  links : p.Links P.bids
  space : Space x y v
  awards : Awards x D P
  ready : w.Ready p
  sibling : w.Sibling (v := v) z
  clear : ClearCase w x y z sat
  credit [Serre.Available.{0}] : w.Credit (x := x) (y := y) P.bids (passage P) P.reader
  ahead : p.C < L
  pay : Match x y D P k L

namespace Opera

variable (o : Opera x y v U w)

abbrev till := office x v o.D

abbrev hearer [Serre.Available.{0}] := o.till.reader x.wharf.st.U

abbrev Packet := (v.edict o.P.bids).Packet

abbrev north := v.legacy o.p.left

abbrev south := v.legacy o.p.right

theorem pos : 0 < o.L := lt_trans o.ready.fits.saddle.pos o.ahead

include o

theorem left : WharfLe x.wharf v.wharf := o.ready.fits.left

theorem right : WharfLe y.wharf v.wharf := o.ready.fits.right

omit o

def load (a : ℚ) : Qty :=
  (o.L * a) • step x + (o.L * a - o.sat) • step y

def shades (a : ℚ) : Chromatic U v.turret :=
  fun t j => o.P.plate t j a 0

end Opera

def extraText (w : Kiosk B) (f : I → Tokens) :=
  fun i => w.right.text i ∪ w.satellite.w i ∪ f i

/-- One aperture in the comparison. -/
structure Ticket (o : Opera x y v U w) where
  a : ℚ
  pref : I → Tokens
  flare : Flare B v.turret (extraText w pref)
  pos : 0 < a
  cash : 0 < o.k a
  usage : Usage v.wheel.U v.wheel.K v.F
    (fun i => v.wharf.roles i \ x.wharf.roles i) pref
  wide : HasWidth v.wheel.U v.F pref (o.load a)
  scale : flare.Scaled v.wheel.U (fun i => o.k a * y.wharf.st.unit w.right.mark i)
  covers : flare.Covers (o.shades a) x.wharf.st w.left.mark (step x)

def crowd (o : Opera x y v U w) : Filter (Ticket o) :=
  comap Ticket.a (𝓝[>] (0 : ℚ))

theorem crowds (o : Opera x y v U w) :
    Tendsto Ticket.a (crowd o) (𝓝[>] (0 : ℚ)) :=
  tendsto_comap

abbrev Ticket.mass {o : Opera x y v U w} (t : Ticket o) := o.k t.a

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
