module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Daybreak
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunshaft

/-!
# Width-limit Ward through actual scalar markings

Request specifically Sunshaft for signing the row endomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Collapse.Mark _root_.CategoryTheory
open scoped Ac NNRat

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {border : Legend.Patch l}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    (r : Spool x U V) (p₀ : a.Photo)

set_option backward.isDefEq.lazyProjDelta false -- for performance

open PIT Teller

abbrev topCost (z) (t : ℚ≥0) : (p₀.counter z).E :=
  t • (p₀.counter z).costs.scalar

abbrev Shafts (z) (t : ℚ≥0) (j) :=
  let D := r.depot p₀ z j
  D.berth.Sunshaft (topCost p₀ z t) (D.sun ((t : ℝ) * D.price.depth))

def shaftRequest (z) (Y : r.Mints p₀ z) (t : ℚ≥0) :
    r.Remind p₀ z Y (topCost p₀ z t) :=
  fun j i => ∃ s : r.Shafts p₀ z t j, i = s.unit _

structure Sunrise (z) (Y : r.Mints p₀ z) : Prop extends r.Daybreak p₀ z Y where
  shafts {t} (ht : 0 < t) : r.Remembered p₀ z Y _ (r.shaftRequest p₀ z Y t)

variable {r p₀}

theorem Daybreak.sunrise [Test.ReturnLaw] [ReliefAPI] [SpokeLaw] [Deposit.BillingLaw]
    {z Y} (h : r.Daybreak p₀ z Y) (f : r.Fits p₀ z) :
    r.Sunrise p₀ z Y where
  toDaybreak := h
  shafts ht := by
    apply h.requested
    exact f.mono fun _ k => (k.sunshaft p₀.B.P.anchor ht).elim fun s => ⟨_, s, rfl⟩

/-- Cue for reading any Daylight at this scalar, thus in
particular for the ones from `shafts`. The resulting test is exactly Ward
(so, in particular, we have invertibility on revived objects). -/
theorem Daybreak.test {z Y} (h : r.Daybreak p₀ z Y) (c) {t : ℚ≥0} (ht : 0 < t)
    {σ u}
    (d : Till.Daylight V (r.paidTills p₀ z (r.pays p₀ z Y)) (topCost p₀ z t) σ u) (X) :
    (r.board p₀ z (r.pays p₀ z Y) c).sun.Ward X ↔ IsIso (DG.atV u X) := by
  let : Module ℚ≥0 (p₀.counter z).dir.desk.E :=
    inferInstanceAs (Module ℚ≥0 (p₀.counter z).E)
  exact h.light.ward_daylight ht d X

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open _root_.CategoryTheory Supply Emission Wall Collapse.Mark PIT

set_option backward.isDefEq.lazyProjDelta false -- for performance

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    (Y : Mint D.berth.B.reader.heart)

/-- Thus after unpacking ReturnsBy with the shaft request,
one can use Glint criteria to read the endomorphism. -/
theorem returned_step {e : P.E} {c} (s : D.berth.Sunshaft e c)
    (p : D.berth.B.test.Feasible Y.metal.C) (X) :
    DG.atV (((D.issue Y p).pay.till.mark e).returned (s.unit _)) X = s.step X :=
  DG.atV_comp _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
