module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.LatticeModifications.Jump
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.CropWage

/-!
# Stationary Mask Bonds

Two ways of presenting local receipts: a global booking, or
cropping through an Era mirror.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} (P : Solo.Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ) {I : Type} (U : UFrame I)

abbrev shadow (y : P.Suit) : Stay W :=
  ((P.pulp t).mirror y).stay

/-- High global citation at a linked mirror Era. Includes the air
and projection credentials so activating them requires no proof
closures. -/
structure Curtain (d : Deck U) (m) (y : P.Suit)
    (s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets) : Prop where
  rank : (P.pulp t).RankDeck θ.pair.face d m
  ready : Ready U (P.seat.dials I) (Gig.Seat.dim S) θ.pair m
  viMirror : ((P.pulp t).mirror y).Viable
  booked : (P.shadow t y).Booked t θ j U d ((P.pulp t).project m) s
  jumps : (P.pulp t).Jumps y
  hit : ((P.pulp t).jump y U).calendar.Match m ((P.pulp t).project m)
  air : ((P.pulp t).jump y U).Air (P.seat.dials I) ((P.shadow t y).seat.dials I)
    (Gig.Seat.dim S) θ.pair.face m ((P.pulp t).project m) 1
  plug : (((P.pulp t).jump y U).calendar.harbor θ.pair.face m
    ((P.pulp t).project m)).Plugged

/-- Either global booking, or high bona fides locally licensed
by an active crossing to the mirror masks. -/
structure Bond (d : Deck U) (m) (r : (P.role d m).sheets) (C : Worth.Patch S) : Prop where
  rank : (P.pulp t).RankDeck θ.pair.face d m
  ci : U.CI
  ready : Ready U (P.seat.dials I) (Gig.Seat.dim S) θ.pair m
  sound : (θ.high j).Sound
  active : Tide.Active (θ.high j) m r
  high : Async (m.station U θ.pair.face) θ.pair r (θ.high j).Wide
  good : Recipe.Good (m.station U θ.pair.face) r (θ.high j).Wide
    (fun q Ω => Almanac.budget (P.fee t θ j q) (C.crop Ω))
  back : C = none ∧ P.Booked t θ j U d m r ∨
    ∃ y s, ∃ (h : P.Curtain t θ j U d m y s),
      Cross h.plug (θ.high j).Wide r (s.crop C)

variable {P t θ j U}
  {d : Deck U} {m : (P.seat.script.theme I).Records}
  {r : (P.role d m).sheets} {C : Worth.Patch S}
  {y : P.Suit} {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}

lemma Booked.bond (h : P.Booked t θ j U d m r) :
    P.Bond t θ j U d m r none :=
  ⟨h.rank, h.ci, h.claim.ready, h.claim.lo, h.claim.active, h.claim.high, h.claim.good,
    .inl ⟨rfl,h⟩⟩

lemma Curtain.scene (h : P.Curtain t θ j U d m y s)
    {D} (v : P.Scene t θ j D) : (P.shadow t y).Scene t θ j D :=
  ⟨v.sky,h.viMirror,v.pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
