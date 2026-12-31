module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive

/-!
# Horizontal appointment through multiple campaigns

Compare Solo.Pulp; this criterion puts simultaneous ordinary
data into a shared desk model. Higher qualifications still needed,
e.g. to buy plaque coupons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open ArithmeticIntersections Arith Supply Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S}

/-- A delegation, leading to the *same* horizontal request for
appointments at each delegate. -/
structure Pack (W : Palace S) (D : Type) where
  seat : Seat W
  donor : D → Donor W
  turn (d : D) : seat.sys.Emb (donor d).out.sys
  y : D → ℕ → S.QuakeShape
  t (d : D) : Terrain (donor d).l (y d)
  face : Face
  sched : Schedule S.clock
  offset : D → S.Leg → ℝ

namespace Pack

variable {D : Type} (p : Pack W D)

abbrev row (d : D) : Row S p.seat.sys where
  o := (p.donor d).out
  l := (p.donor d).l
  y := p.y d
  turn := p.turn d
  t := p.t d

variable [VelocityKit.{0}]

abbrev ask : p.seat.script.Request :=
  ⟨Tender.agenda (tariff p.row), (W.bg.fuel S).regulator p.sched⟩

abbrev pulp (d : D) : Pulp W where
  toDonor := p.donor d
  seat := p.seat
  turn := p.turn d
  face := p.face
  ask := p.ask
  sched := p.sched
  y := p.y d
  t := p.t d
  offset := p.offset d

def Sent : Prop := Hydra p.row p.face ∧ ∀ d, (p.pulp d).Fits

end Pack

open Couture

variable [VelocityKit.{0}]

/-- Viability and Seat existence criteria. -/
class Diplomatic (W : Palace S) : Prop where
  viable {D : Type} [Finite D] (p : Pack W D) : p.Sent → ∀ d, (p.pulp d).Viable
  dress {X : WireSys W.bg.N} (D : Donor W) (turn : X.Emb D.out.sys) :
    Nonempty (RankDress X.op W.M) ∧ ∀ m, ∃ y : RankDress X.op W.M, y.m = m

variable [Diplomatic W]

lemma Pack.Sent.viable {D : Type} [Finite D] {p : Pack W D}
    (h : p.Sent) (d : D) : (p.pulp d).Viable :=
  Diplomatic.viable p h d

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
