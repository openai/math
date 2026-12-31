module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Certified
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Exposure

At ambient Day, we can use various credentials simultaneously on
a single visit — and even at a single vertex (through three visits).
Here we verify availability of some ingredients, e.g. Age and Bright
at an attained appointment on a RankVisit. Activation:
`ExposureDay`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exposure

open ArithmeticIntersections Arith Supply Solo Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

/-- At any viable appointment; see `prepared`. -/
structure Prepared [W.Installed] (P : Pulp W) : Prop where
  duty : P.Duty P.pol
  certified : P.Certified
  bright : P.seat.sys.Attained → (W.hall.globe P.seat.dress).Bright
  years (I : Type) : (W.hall.globe P.seat.dress).years I = P.seat.years I
  actual {I : Type} {U : UFrame I} {d : Deck U} {F n w} : P.ActDeck F d n w →
    ((P.film P.pol).years w).Age U ((P.plate P.pol).buttons w) (fun _ => S.clock.totalDim)
      d F n
  /-- To form an ActDeck from such a RankDeck: use ok (second proof here),
  the original OnDeck, and any aperture series with the required property (.wide). -/
  realize {I : Type} {U : UFrame I} {d : Deck U} {F m} : P.RankDeck F d m →
    (P.cable (.id U)).Goes d m (P.realize m) ∧ (P.target I).OK d (P.realize m)
  horizontal {I : Type} {U : UFrame I} {d : Deck U} {F m} : P.RankDeck F d m →
    ((W.hall.globe P.seat.dress).years I).Age U (P.seat.dials I) (fun _ => S.clock.totalDim)
      d F m

theorem prepared [W.Installed] [W.Equipped] [Solo.Desk W] [Morning W]
    (P : Pulp W) (v : P.Viable) : Prepared P where
  duty := v.duty
  certified := P.certified v
  bright := Morning.bright P
  years _ := rfl
  actual h := h.age v.toFits v.duty.warm
  realize h := ⟨P.goes_realize _ _, h.realize_ok v⟩
  horizontal h := h.age v.duty.toAwake

/-- At any Site: RankVisit on X, Y, union; and more. -/
structure Triplet {I : Type} {U : UFrame I} (H : Plaza.Station W U)
    (D : Daylight S) (r : Reservoir) : Prop where
  ci : U.CI
  viable : H.p.Viable
  attained : H.p.seat.sys.Attained
  globe : W.hall.globe H.p.seat.dress = H.star
  bright : H.star.Bright
  together : H.p.RankDeck H.θ.pair.face {H.i.card} H.recd
  x : H.p.RankDeck H.F {H.i.card} H.recd
  y : H.p.RankDeck H.G {H.i.card} H.recd
  apart : Disjoint H.F.slots H.G.slots
  backed (b : Bool) (q : H.Pulse) : H.Clear D r b q →
    (H.p.seat.lights q.o I).Backed U (if b then H.F else H.G) H.a H.recd (H.p.seat.dials I)
      (fun _ => S.clock.totalDim)

/-- Readiness everywhere at once. -/
structure Ready (W : Palace S) [W.Installed] (D : Daylight S) (r : Reservoir) (c : Census) :
    Prop where
  desk : Solo.Desk W
  gusts : Gusts W
  morning : Morning W
  port : Port W D r c
  pulp (P : Pulp W) : P.Viable → Prepared P
  site {I : Type} {U : UFrame I} (H : Plaza.Station W U) : H.Site D r → Triplet H D r

theorem ready [W.Installed] [W.Equipped] [Solo.Desk W] [Morning W] [Gusts W]
    {D : Daylight S} {r : Reservoir} {c : Census} (p : Port W D r c) :
    Ready W D r c where
  desk := inferInstance
  morning := inferInstance
  gusts := inferInstance
  port := p
  pulp := prepared
  site H h := {
    ci := h.ci
    viable := h.viable
    attained := h.attained
    globe := rfl
    bright := (prepared H.p h.viable).bright h.attained
    together := h.rank
    x := h.rank_side true
    y := h.rank_side false
    apart := by
      have q := h.fair.sky.pair
      change Disjoint H.θ.pair.fy.slots H.θ.pair.fx.slots
      rw [q.right, q.left, Finset.disjoint_singleton_left, Finset.mem_singleton]
      exact q.ne.symm
    backed := by
      intro b q clear
      have e : (if b then H.F else H.G) = (H.θ.site H.t).side b := by cases b <;> rfl
      rw [e]
      exact p.rankBacking h.viable h.range_a (h.rank_side b) clear
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Exposure
