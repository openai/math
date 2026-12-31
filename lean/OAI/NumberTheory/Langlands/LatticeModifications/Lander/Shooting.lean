module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse

/-!
# Shooting with payments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Tape

variable (x : Tape P D) (r : s.Record) (e : ℝ) (flap : Option Tray)

abbrev patch : s.Record := { r with tray := flap.getD r.tray }

open Classical in
def resend (A : Badges) :
    Mor ((x.spark (patch r flap) e).amb.v A) ((P.actor.chart r).book.v A) :=
  match flap with
  | none => (x.spark r e).send A
  | some T => if h : T = r.tray then by subst T; exact (x.spark r e).send A else 0

abbrev replay : Spark S D (patch r flap).tray.badgeZoom
    (P.win.locker e).gear (P.actor.chart r).book where
  amb := (x.spark (patch r flap) e).amb
  seed := (x.spark (patch r flap) e).seed
  stamp := (x.spark (patch r flap) e).stamp
  send := x.resend r e flap

lemma wrap {flap} (h : r.tray = (patch r flap).tray)
    (Q : (T : Tray) → Spark S D T.badgeZoom (P.win.locker e).gear
      (P.actor.chart r).book → Prop)
    (p : Q r.tray (x.spark r e)) :
    Q (patch r flap).tray (x.replay r e flap) := by
  cases flap with
  | none => exact p
  | some T =>
    change r.tray = T at h
    subst T
    unfold replay
    have w : x.resend r e (some r.tray) = (x.spark r e).send := by
      funext A
      rw [resend, dite_eq_left rfl]
    rw [w]
    exact p

end Tape

/-- Arrangements for actual shooting with era payments.
Nominal width `W` (viewed bare); fiscal width `e`. -/
structure Shooting (x : Tape P D) (U : UFrame I) (y : ℕ → S.QuakeShape) where
  d : Deck U
  m : (s.theme I).Records
  T : I → Terrain l y
  W : ℝ
  e : I → ℝ
  /-- Optional tray override. Required to synchronize chip flights on the nose
  along the *whole* year trajectory, even if the records have off-filter glitches. -/
  flap : I → Option Tray := fun _ => none

namespace Shooting

open Custodian

variable (a : Shooting x U y)

abbrev run : Run E (s.theme I) where
  actor := P.actors I
  win _ := P.win
  d _ := a.W
  e := a.e

abbrev station (g : Face) := a.m.station U g

abbrev h := a.run.holder a.m

abbrev lamps := (a.run.paid a.m).lamp

abbrev b : Books a.h.gears := fun i => (P.actor.chart (a.m i)).book

/-- Record at which the sparks are taken (sent to the original chart). -/
abbrev back : I → s.Record := fun i => Tape.patch (a.m i) (a.flap i)
abbrev z := Tape.filmZoom a.back

abbrev series := fun i => x.replay (a.m i) (a.e i) (a.flap i)

lemma acct {i} (j : (a.m i).tray = (a.back i).tray)
    {M : Type*} (t : Terrain l y) (q : Fuel) (A) (site : t.poses A → M) :
    (a.series i).acct t q A site = (x.spark (a.m i) (a.e i)).acct t q A site :=
  x.wrap _ _ j (fun _ k => k.acct t q A site = _) rfl

variable (H : Fleet R p)
variable {σ : Type} {Z : Finset ℕ}

abbrev epoch := a.d.epoch
abbrev year := a.epoch.inn
abbrev mask (i) := (a.d.tray i).badges


/-- Traits of all eligible booklets for this shooting.
At each inhabited slot set we need actual accounts; at unused slots
there may be no compatible pose-to-site map. -/
def Stores (Z : Finset ℕ) {M : Type*} (b : Booklet a.h a.b M) : Prop :=
  ∀ A, A.slots = Z → ∀ i, ∃ site,
    b.page A i = (a.series i).acct (a.T i) (H.ore S) A site

abbrev booklet (G : Legend l y Z σ) : Booklet a.h a.b G.O.S where
  page A i := (a.series i).purse (a.T i) (H.ore S) G A

lemma stores_booklet (G : Legend l y Z σ) : a.Stores H Z (a.booklet H G) :=
  fun _ _ _ => ⟨_,rfl⟩

def rates (i : I) : Vacuum.RateCard :=
  (H.ore S).rates (a.T i).sched (a.d.tray i)

/-- Concrete salary period; uses one fixed paint. -/
@[instance_reducible]
def period (g : Face) (G : Legend l y Z σ) (t : Terrain l y) (lit : a.run.Lit) :
    Custodian.Period (a.station g) a.h G.O where
  D := a.d
  lit := lit
  b := a.b
  booklet := a.booklet H G
  W := a.W
  paint := G.paint t g
  c := a.rates H

structure Booked (f : Face) : Prop where
  under : a.d.Under f
  ok : (P.film.patch a.T).OK a.d a.m
  winter : Terrain.Season.In f a.T a.epoch
  pos : 0 < a.W
  high (i) : a.W ≤ a.e i
  deep : Tendsto a.e U.f atTop
  back (i) : (a.back i).tray = a.d.tray i

end Shooting
end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
