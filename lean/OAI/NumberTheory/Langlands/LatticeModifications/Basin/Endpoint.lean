module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Reindex
public import OAI.NumberTheory.Langlands.LatticeModifications.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Daisle
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Bolt

/-!
# Horizontal credential API

We want the `Endpoint` licenses on a lineup for short palettes.
In particular this earns ordinary, W, K credentials at appointments
for any such palette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Basin

set_option autoImplicit false

open ArithmeticIntersections Arith Supply ArithmeticShtukas Billet

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {L : Lineup W I} {J : S.Leg → Bool} {h : Face}

/-- Common part of a K appointment (`Counter`, minus seat and face). -/
structure Banner (L : Lineup W I) (h : Face) where
  ask : L.seat.script.Request
  sched : Schedule S.clock
  pair : Stereo.Twin
  left : pair.fx
  right : pair.fy
  w : S.clock.Panel → ℝ
  hi : ℝ
  j : ℚ

open Clearance Latitude in
/-- Driver data of a K appointment, at fixed palette with face h. -/
structure Cell (b : Banner L h) where
  d : I
  offset : S.Leg → ℝ
  n : Anchor.Cradle (L.donor d).l L.a
  D : Domain S.clock
  card : TariffCard

variable {b : Banner L h} (c : Cell b)

abbrev Banner.counter (b : Banner L h) : Storm.Counter W :=
  ⟨L.seat, h, b.ask, b.sched, b.pair, b.left, b.right, b.w, b.j, b.hi⟩

namespace Cell

abbrev rider : Storm.Rider b.counter L.a :=
  ⟨L.donor c.d, L.turn c.d, c.offset, c.n, c.D, c.card⟩

abbrev stay := c.rider.stay
abbrev tune := c.rider.tune
abbrev t (X) := L.t X c.d

end Cell

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Cell.Valid (hot : Hot L J) (D : Daylight S) (X : Col → S.clock.Color) : Prop where
  cradle : c.n = (hot c.d).cradle
  scene : c.stay.Scene (c.t X) c.tune b.j D

/-- Licenses at one short palette:
* Ordinary credentials through the lineup, in particular
  one agenda viable at all drivers (Knot).
* Bright for coastal exhibits (part of getting W credentials).
* K credentials: joint booking and joint high readings; here as a
  pairwise `Bolt`, with through-all corollaries in `Earn.Assembly`. -/
structure Earn (hot : Hot L J) (D : Daylight S) (h : Face)
    (X : Col → S.clock.Color) : Prop where
  trip : L.Trip h X
  bright {m : L.Seal} (e : Exhibit L m) : e.Good → e.Coastal → e.Bright h X
  bolt {b : Banner L h} (c c' : Cell b) : c.Valid hot D X → c'.Valid hot D X →
    Storm.Bolt c.rider (c.t X) c'.rider (c'.t X)
  globe : Legation.Globe (L.pack h X).row h
  knot : L.Knot h X

structure Endpoint (L : Lineup W I) (J) (D : Daylight S) : Prop where
  ready [Finite I] : L.Ready
  hot : Hot L J
  earn (h : Face) (X) : h.Nonempty → (∀ d, (L.style J).Short (L.donor d).p h X) →
    Earn hot D h X

structure Empire (L : Lineup W I) (J) (D : Daylight S) : Prop extends Endpoint L J D where
  roster {I' : Type} [Nonempty I'] (f : I' → I) : Endpoint (L.reindex f) J D

end OAI.NumberTheory.Langlands.LatticeModifications.Basin
