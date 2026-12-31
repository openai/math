module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule

/-!
# A horizontal actor with one stationary appointment

For unary era measurements, including the case where the horizontal layer
is itself set up on an actual outpost's wires.

* `Seat`: a horizontal layer over the arithmetic world (passive wires,
  costume for the rank-only actor).
* `Donor`: where to film.
* `Pulp`: Stationary request, single appointment of this seat at this
  donor. Fixed terrain and frame shift; no width, deck, tempo, active era
  chosen yet. The vocabulary itself doesn't assume e.g. ordinary,
  absolute, short, or all tags synchronized.
* Special-case unary users may need extra credentials (clearance, a
  presentation of the request by quotes, booster agreements, etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- Where we're sitting. -/
structure Seat (W : Palace S) where
  sys : WireSys W.bg.N
  dress : RankDress sys.op W.M

/-- One of the strong donors. -/
structure Donor (W : Palace S) where
  p : Nat.Primes
  strong : S.Strong p
  e : (W.B.prime p).Eval
  l : S.Scope p

namespace Donor

variable (D : Donor W)

abbrev out := W.o D.p D.e
abbrev act := W.act D.p D.e

abbrev script := W.bg.script S D.out.sys

end Donor

abbrev Seat.script (x : Seat W) := W.bg.script S x.sys

/-- One appointment. -/
structure Pulp (W : Palace S) extends Donor W where
  seat : Seat W
  turn : seat.sys.Emb toDonor.out.sys
  face : Face
  ask : seat.script.Request
  sched : Schedule S.clock
  y : ℕ → S.QuakeShape
  t : Terrain toDonor.l y
  offset : S.Leg → ℝ

namespace Pulp

variable (P : Pulp W)

abbrev patch (I : Type) : (P.seat.script.theme I).Patch := fun _ => P.ask

/-- Briefing factor (ratio of pixels seat/donor on the face, when fitting). -/
abbrev vol := S.clock.vol P.offset

structure Fits : Prop where
  nonempty : P.face.Nonempty
  fits : Terrain.Fits P.face P.t
  price : P.ask.scale = (W.bg.fuel S).regulator P.sched
  displacement : ∀ a ∈ P.face,
    P.t.sched.relative a - P.sched.relative a = S.clock.shift P.offset 0

theorem Fits.fueled {P : Pulp W} (h : P.Fits) {I : Type} (U : UFrame I) :
    (P.patch I).Fueled U (W.bg.fuel S) (fun _ => P.sched) :=
  .of_forall fun _ => h.price

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
