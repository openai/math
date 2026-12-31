module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# D-plus comparison path

We extend the legacy rank hub to an endpoint using literal d-dust.
The path itself consists of enlargement arrows (legacy-singleton to
common, middle to common; middle to common', literal to common'),
inverted on alternate legs.

The relation of the annual mechanisms along the path to the raw
assays and the schedules are authenticated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open _root_.CategoryTheory DG Supply Emission

variable [Serre.Available.{0}]
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}

namespace Mount

variable (p : Mount U)

structure Leg (y : Years K T) (k j : T.Records) : Prop where
  aug : Theme.Records.Augment U p.F k p.F j 1
  sale : (y.stage U).Sale .direct p.F k p.F j 1
  iso : IsIso (y.next U .direct p.F k p.F j)

abbrev cat (y : Years K T) (j : T.Records) :=
  (y.venue U .direct p.F j).C

variable (x : Years K T) (m : T.Records)

/-- Four legs. Endpoints use the years-extension mechanism at the
three single-lane and two double-lane decks. The starting scene of the
comparison is literally the given one. -/
structure Route where
  y : Years K T
  buttons : y.Buttons
  mid : T.Records
  dst : T.Records
  ab : T.Records
  bc : T.Records
  same : x.scene U p.F m = y.scene U p.F m
  one : p.Leg y m ab
  two : p.Leg y mid ab
  three : p.Leg y mid bc
  four : p.Leg y dst bc

  age_a : y.Age U buttons p.dims {p.a} p.F m
  age_b : y.Age U buttons p.dims {p.b} p.F mid
  age_c : y.Age U buttons p.dims {p.c} p.F dst
  deck_ab : ab.decks p.ab p.F
  deck_bc : bc.decks p.bc p.F

variable {p x m}

def Leg.arrow {y : Years K T} {k j : T.Records} (l : p.Leg y k j) :
    p.cat y k ≅ p.cat y j :=
  @asIso _ _ _ _ _ l.iso

abbrev Route.target (r : p.Route x m) :=
  p.cat r.y r.dst

def Route.lift (r : p.Route x m) :
    p.cat x m ≅ r.target :=
  eqToIso (congrArg (fun scene => (scene.sec .direct).C) r.same) ≪≫
    r.one.arrow ≪≫ r.two.arrow.symm ≪≫ r.three.arrow ≪≫ r.four.arrow.symm

end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
