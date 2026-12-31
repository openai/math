module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-!
# Contract: limiting-width seed edges

Here the tester is the actual `Playbill.test`, not claiming it is identical
to the tester of MS `windows:tester`; calibrating testers is separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

/-- Data of a bare station. -/
structure Port (K : Ac.{0}) [Tensor K] (T : Theme I) where
  x : Years K T
  U : UFrame I
  F : Face
  m : T.Records

namespace Port
variable (P : Port K T)

abbrev Valid := ∃ p s d, P.x.Age P.U p s d P.F P.m

abbrev M := P.x.machine P.m
abbrev H := (P.x.stage P.U).hedge P.m P.F
abbrev v := P.x.viewer P.m
abbrev bill := (P.x.stage P.U).bill P.F P.m
abbrev heart := P.bill.reader.heart
abbrev A := P.x.scene P.U P.F P.m
abbrev D := P.x.venue P.U .direct P.F P.m
abbrev G : P.bill.seeds.Rep P.D.C.Obj := P.A.gen .direct

abbrev V := {a // P.H.Grown a}
abbrev Shot (a b : P.V) := Shoot P.M a.val b.val

/-- Current-width seed edge (original). -/
abbrev Old (a b : P.V) := P.H.Arrow a.val b.val

/-- Limiting-width seed edge. -/
structure Edge (a b : P.V) where
  shoot : P.Shot a b
  width : a.val.width ≤ b.val.width
  supports : ∀ᶠ i in P.U.f, (P.M.bench i).s.Supports (P.H.region i) (shoot.val i).arr

abbrev seed : Graph := ⟨P.V,P.Edge⟩

abbrev key (a : P.V) : P.bill.seeds.Obj := (a,0)

abbrev bond (a : P.V) : P.D.C.Obj := P.G.obj (P.key a)

def horizon {a b} (e : P.Old a b) : P.bill.seeds.edge (P.key a) (P.key b) :=
  .horizontal e _

def old {a b} (e : P.Old a b) : P.bond a ⟶ P.bond b :=
  P.G.map (P.horizon e)

abbrev live (a : P.V) := P.bill.roll.live (P.key a)

def paint {a b} (f : P.Shot a b) (p : P.bill.test.Packet) :
    P.bill.roll.obj (P.key a) p ⟶ P.bill.roll.obj (P.key b) p :=
  P.bill.reader.map _ _ (P.bill.stampMX (i := P.key a) (j := P.key b) f.mx p.val)

def roll : Roll P.seed P.bill.test.Packet P.heart.C where
  live a := P.live a
  obj a := P.bill.roll.obj (P.key a)
  map a := P.bill.roll.map (P.key a)
  stroke f := P.paint f.shoot

/-- Equality of germs as seen by the bare viewer. -/
def Same {a b} (f g : P.Shot a b) : Prop :=
  ∀ᶠ i in P.U.f, (P.v.lamp i).eye.map (f.val i).arr = (P.v.lamp i).eye.map (g.val i).arr

/-- An extension of the representation on seeds to limiting-width edges. -/
structure Extension where
  bonus {a b} (f : P.Edge a b) : P.bond a ⟶ P.bond b

abbrev look (Y : Mint P.heart) := P.bill.studio.look Y P.F.cone .direct

namespace Extension
variable {P} (e : P.Extension)

abbrev seeds : P.seed.Rep P.D.C.Obj := ⟨P.bond, e.bonus⟩

variable (Y : Mint P.heart)

abbrev tested : P.seed.Rep (P.bill.test.Rep Y.metal.C).Obj :=
  e.seeds.post (P.look Y).h

/-- Scene to be sealed: actual tester venue, evaluation e.tested (to be
authenticated from its drawings). -/
abbrev scene (h : P.bill.test.Feasible Y.metal.C) : Scene P.F.cone :=
  ⟨P.bill.test.venue Y.metal.price h, P.seed, e.tested Y⟩

/-- Cost accounting for bonus edges, in particular each is already
a right fraction using current-width edges. Equation follows from comp & old. -/
structure Accounted : Prop where
  enlarge {a b} (f : P.Old a b) : ∃ g : P.Edge a b, g.shoot = f.shoot
  old {a b} (f : P.Old a b) (g : P.Edge a b) :
    g.shoot = f.shoot → e.bonus g = P.old f
  comp {a b c} (f : P.Edge a b) (g : P.Edge b c) (w : P.Edge a c) :
    P.Same w.shoot (f.shoot.seq g.shoot) → e.bonus w = e.bonus f ≫ e.bonus g
  zero {a b} (f : P.Edge a b) : P.Same f.shoot 0 → e.bonus f = 0
  add {a b} (f g w : P.Edge a b) :
    P.Same w.shoot (f.shoot + g.shoot) → e.bonus w = e.bonus f + e.bonus g
  agree {a b} (f g : P.Edge a b) : P.Same f.shoot g.shoot → e.bonus f = e.bonus g
  id {a} (f : P.Edge a a) : f.shoot = Shoot.id _ _ → e.bonus f = 𝟙 _
  denom {a b} (f : P.Edge a b) :
    ∃ (c : P.V) (d : P.Old b c) (n : P.Old a c),
      IsIso (P.old d) ∧ n.shoot = f.shoot.seq d.shoot ∧
      e.bonus f ≫ P.old d = P.old n

/-- This station D, prices, generators and Look to actual tester are
a direct seal of limiting-width seeds, up to enhanced equivalence.
Works for *any* Good mint of ratio 1. -/
structure Certified : Prop extends e.Accounted where
  draws (Y : Mint P.heart) (r : ℝ) (y : Y.Good r) :
    (P.bill.test.portrait Y.metal).Draws (P.roll.post Y.up) (e.tested Y)
  direct (Y : Mint P.heart) (y : Y.Good 1) :
    ∃ h : P.bill.test.Feasible Y.metal.C,
      (e.scene Y h).Ready ∧
      ∃ i : ((e.scene Y h).sec .direct).C ≅ P.D.C,
        (e.scene Y h).At .direct P.D.P.price e.seeds 1 i.hom ∧
        i.hom ≫ P.look Y = (e.scene Y h).see .direct

end Extension

end Port

/-- Authenticity at all valid bare stations. -/
class Law : Prop where
  certified {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    [Serre.Available.{0}] (P : Port K T) (h : P.Valid) :
    ∃ e : P.Extension, e.Certified

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus
