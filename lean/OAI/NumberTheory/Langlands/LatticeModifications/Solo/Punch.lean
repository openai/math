module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single

/-!
# Permission for a horizontal layer: statutory presentation on a static slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Filigree Wall Supply KH Filter Moray ArithmeticIntersections Arith Couture
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  {D : Daylight S} {r : Reservoir} {c : Census}

section Travel

variable [Serre.Available.{0}]

/-- Day certificate for an actual donor. Holds simultaneously (see `Day.MorayClosure`). -/
structure Donor.Pier (A : Donor W) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  warrant : A.act.Warranty W.shop A.l (W.fleet A.p)
  ignition : Ignition D r c warrant
  lens : Moray.Lens D r c A.out A.l

/-- Pier law, same parameters throughout. -/
def Port (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop :=
  ∀ A : Donor W, A.Pier D r c

end Travel

namespace Pulp

/-- Accepted rank opal, witnessing an actual purchase upon visit.

This is a hypothesis on the horizontal layer.
-/
abbrev Punch (P : Pulp W) (D : Daylight S) (r : Reservoir)
    {g : Rise P.l Unit} (M : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) (v : S.FanMap)
    (R : W.bg.Opals S P.seat.sys) :=
  M.Clear (o := P.out) D r K P.t f j v (R.visit P.turn)

/-- Rank can back purchase at any plaque. Does not include Viability
or that the unary face is a subface. -/
structure Buys (P : Pulp W) (D : Daylight S) (r : Reservoir)
    {g : Rise P.l Unit} (M : Pantry g)
    (K : Set S.clock.Color) (f : Face) (j : ℕ) : Prop where
  gate : M.Gate r K P.t f j
  issue (v : S.FanMap) : ∃ R, P.Punch D r M K f j v R

variable {P : Pulp W} {f : Face}
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (P.script.theme I).Records} {w : I → ℝ}

lemma ActDeck.watch (h : P.ActDeck f d m w)
    {H} (wa : P.act.Warranty W.shop P.l H) (fit : P.Fits) :
    Watch wa P.t f P.face d m w :=
  ⟨⟨h.sub,fit.fits,h.under,h.covers⟩,h.wide,h.ok⟩

lemma buys [Serre.Available.{0}]
    {g : Rise P.l Unit} {M : Pantry g} {K j}
    (stop : P.Pier D r c)
    (gate : M.Gate r K P.t f j)
    (draw : ∀ v, M.PointDraw D K P.t f j v (o := P.out) P.turn) :
    P.Buys D r M K f j :=
  ⟨gate, fun v => (draw v).serve gate stop.ignition.fuel stop.lens⟩

end Pulp

namespace Donor

variable {A : Donor W} (suit : A.Suit) {y : ℕ → S.QuakeShape} (face : Face)
  {t : Terrain A.l y} (s : Schedule S.clock) (off : S.Leg → ℝ)
  [Serre.Available.{0}] (stop : A.Pier D r c)
  {g : Rise A.l Unit} {M : Pantry g} {K f j}
  (gate : M.Gate r K t f j)

include stop gate

theorem single_draw (v : S.FanMap) :
    M.PointDraw D K t f j v (o := A.out) (A.single suit face t s off).turn :=
  stop.lens.point gate v

theorem single_buys :
    (A.single suit face t s off).Buys D r M K f j :=
  Pulp.buys stop gate (single_draw suit face s off stop gate)

end Donor

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
