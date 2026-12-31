module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Commission
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Circuit
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Glitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Money
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing
import OAI.NumberTheory.Langlands.LatticeModifications.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CropActive

/-!
# Returning a paid treaty

Suppose a broker pays for globally booked Era dyads and unary
backing is available at any approving station.
Then the crops bought on bond earn too:

* visit both pulse credentials to the mirror Era
* apply broker there
* crop (invoice)
* return through the same jump with currency unchanged.

Here on kit assumptions; closure separate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission Wall Solo ArithmeticShtukas Gig Choreo
open Couture Cuisine Primetime Lease

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

variable (W : Palace S) (ρ : Reservoir) (D : Daylight S)

/-- Commission application. -/
structure Fair where
  P : Stay W
  g : Rise P.l Unit
  t : Terrain P.l (fun _ => g.y ())
  θ : Tune P.l (g.y ())
  p : Zither.Plans g t θ
  v : Bool → S.FanMap
  o : Bool → W.bg.Opals S P.seat.sys
  scene : P.Scene t θ p.j D
  harm : p.Harmonious D ρ
  jets : Shoots p.salon.flare
  paid (b : Bool) : (P.pulp t).Punch D ρ p.pantry p.K
    (p.P.side b) (p.P.s.slot b) (v b) (o b)

namespace Fair
variable {W ρ D} (x : Fair W ρ D)

abbrev zoom := x.p.harp.zoom x.v
abbrev level := x.θ.high x.p.j
abbrev pulp := x.P.pulp x.t

variable {I : Type} {U : UFrame I} {d : Deck U}
  {m : (x.P.seat.script.theme I).Records}
  {y : x.P.Suit}
  {s : ((x.P.shadow x.t y).role d (x.pulp.project m)).sheets}

abbrev mirror (h : x.P.Curtain x.t x.θ x.p.j U d m y s) :
    Fair W ρ D where
  P := x.P.shadow x.t y
  g := x.g
  t := x.t
  θ := x.θ
  p := x.p
  v := x.v
  o b := (x.o b).visit x.P.turn
  scene := h.scene x.scene
  harm := x.harm
  jets := @x.jets
  paid := x.paid

omit [Reamp] [Serre.Available] in
theorem mono (C : Worth.Patch S) (i q b b' Ω)
    (h : x.zoom.cross i q b b' Ω) :
    x.zoom.cross i q b b' (C.crop Ω) :=
  ⟨h.1, fun d hd => h.2 d (closure_mono (C.crop_le Ω) hd)⟩

end Fair

/-- Broker pays global booking at every fair. -/
def Cashier : Prop :=
  ∀ (x : Fair W ρ D) {I : Type} {U : UFrame I} {d m r},
    x.P.Booked x.t x.θ x.p.j U d m r →
      PairTreaty x.zoom r (x.P.uplights x.o I) ((x.P.vol ^ 2)⁻¹)

/-- Opal authorization and unary backing, along any crop. -/
structure FairStaff : Prop where
  official : W.shop.Official
  conductive (x : Fair W ρ D) : x.P.seat.tailor.Conductive
  pair (x : Fair W ρ D) (C : Worth.Patch S)
      {I : Type} {U : UFrame I} {d : Deck U} {m}
      {r : (x.P.role d m).sheets} :
    x.pulp.RankDeck x.θ.pair.face d m →
    Room x.level (x.P.seat.dials I) (Gig.Seat.dim S) r →
    PairRoom (C.focus x.zoom) (x.P.seat.dials I) (Gig.Seat.dim S) r
      (x.P.uplights x.o I)

namespace FairStaff

variable {W ρ D} [RankQuotients.{0}]
  (a : FairStaff W ρ D) (x : Fair W ρ D)
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (x.P.seat.script.theme I).Records}
  {r : (x.P.role d m).sheets}
  {y : x.P.Suit}
  {s : ((x.P.shadow x.t y).role d (x.pulp.project m)).sheets}
  {C : Worth.Patch S}

include a

theorem hop (h : x.P.Curtain x.t x.θ x.p.j U d m y s)
    (cross : Tide.Cross h.plug x.level.Wide r (s.crop C)) :
    PairHop (C.focus x.zoom) (x.pulp.jump y U) 1 (x.P.seat.dials I)
      ((x.mirror h).P.seat.dials I) (Gig.Seat.dim S) r (s.crop C)
      (x.P.uplights x.o I) ((x.mirror h).P.uplights (x.mirror h).o I) where
  air := h.air
  positional := h.hit
  stable := (h.jumps.ignited U).stable.calendar
  plug := h.plug
  cross := cross
  pos := zero_lt_one
  tw i := ((h.jumps.done U).glitter
    a.official (a.conductive x) (Filter.Eventually.of_forall fun _ => a.conductive (x.mirror h))
    (Hallway.Threads.visit (.id U) x.P.turn (fun _ => x.o i)) _ _ _).1

variable [Tide.Coast] (law : Terminus.Whistle) (ferry : RenewLaw)
  (cash : Cashier W ρ D)
include law ferry cash

theorem returns (b : x.P.Bond x.t x.θ x.p.j U d m r C) :
    PairTreaty (C.focus x.zoom) r (x.P.uplights x.o I) ((x.P.vol ^ 2)⁻¹) := by
  rcases b.back with ⟨rfl,v⟩ | ⟨y,s,h,cross⟩
  · exact cash x v
  -- Transport back to this seat
  have := b.ci
  have k := h.booked
  have ac := k.claim.active.crop C
  apply ((a.hop x h cross).treaty law ferry
    (a.pair x C b.rank ⟨b.sound,b.ready,b.ci,b.active.live,b.active.switching⟩)
    (a.pair (x.mirror h) C k.rank
      ⟨k.claim.lo,k.claim.ready,k.ci,ac.live,ac.switching⟩)
    (one_mul _)).mpr
  -- Therefore it suffices to pay at the mirror
  exact (cash (x.mirror h) k).crop C k.claim.good (x.mono C)

theorem commission : Commission W ρ D :=
  fun P g t θ p v o scene harm jets paid _ _ _ _ _ _ b =>
    a.returns ⟨P,g,t,θ,p,v,o,scene,harm,jets,paid⟩ law ferry cash b

end FairStaff

variable {W ρ D} [W.Equipped] [W.Installed] [Desk W] [Gusts W]

theorem fairStaff {c} (p : Port W D ρ c) : FairStaff W ρ D where
  official := W.official
  conductive x :=
    ((W.silk_actual x.P.p x.P.e).of_emb x.P.turn).conductive x.P.seat.dress
  pair x C _ _ _ _ _ rank room := by
    have k : Agreement x.P x.t x.θ x.p.j x.P.pol x.o (C.focus x.zoom) := {
      hi := rfl
      apertures _ := x.harm.pos
      stairs i := by
        have u := (x.paid i).stairs (p _) x.scene.vi.toFits x.P.pol
          ⟨x.harm.pos, x.harm.lt⟩
        cases i <;> exact ⟨_,u⟩
    }
    exact k.seatRoom x.scene.vi.duty rank room

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
