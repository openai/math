module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law
public import OAI.NumberTheory.Langlands.Under
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover

/-!
# House: port landing

In a fixed arithmetic limit the laws upgrade from lattice formulas to actual bundle
realizations. For two ports with equal costs, an integral arrow between realizations,
with clear graph, lifts to the shipping diagrams. **The same sequence lifts for
all moves**. More precisely, we only need transports of a clear graph of rational
arrow; this lifts any moved integral arrow threading that graph, whenever there is one.

* `Boat`: presentation of a bundle on a known generic in a trimmed limit
* `House`: assignment of forms to ports + bridges to boats
* `House.Valid`: rules
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections Arith

variable {I : Type} {U : UFrame I}
variable {R T L : Arith} {s : Map T L}
variable [Serre.Available.{0}]
variable (l : ALim U (fun _ => R) s)

/-- Trimmed bundle framed on given raw object. -/
structure Boat (X : Raw U R) where
  B : T.Bundle
  e : IsoA (s.g B.gen) (l.under X)

variable {l}
namespace Boat

variable {X Y : Raw U R}

def form (b : Boat l X) : Form (l.under X) :=
  (s.bundle b.B).form.reframe b.e

def Threads (b : Boat l X) (c : Boat l Y)
    (f : Mor X Y) (g : Mor b.B.obj c.B.obj) : Prop :=
  s.g.map (b.B.map c.B g) ≫ₐ c.e.hom = b.e.hom ≫ₐ l.under.map f

def Covers (b : Boat l X) (x : Sb X) (y : b.B.Cut) : Prop :=
  b.e.hom.push (s.g.sub y) = l.under.sub x

@[instance_reducible]
def tensor (b : Boat l X) (c : Boat l Y) : Boat l (X ⊗ₒ Y) where
  B := b.B.tensor c.B
  e := (s.gT.mul _ _).symm.trans ((b.e.tensor c.e).trans (l.under.mul _ _))

@[instance_reducible]
def plus (b : Boat l X) (c : Boat l Y) : Boat l (bip X Y) where
  B := b.B.bip c.B
  e := (s.g.bipIso ..).trans ((bip.iso b.e c.e).trans (l.under.bipIso ..).symm)

@[instance_reducible]
def reframe (b : Boat l X) (i : IsoA X Y) : Boat l Y :=
  ⟨b.B, b.e.trans (l.under.iso i)⟩

end Boat

variable [R.NeutralTensor] {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

variable {X Y : Clear U R}

/-- Cost-prescribed shipping, optionally with motion. -/
@[instance_reducible]
def shipping (v : Place R) (c : I → ℝ) (ζ : Option (I → TimeGroup G)) (i : I) :
    AddMap (res D).R R :=
  match ζ with
  | none => D.twist false v (c i)
  | some z => D.moved false v (c i) (z i)

def rotateShip (v : Place R) (c : I → ℝ) (ζ : Option (I → TimeGroup G)) (i : I) :
    (shipping D v c ζ i).Mover (res D).F R.nInclT :=
  match ζ with
  | none => (res D).realize.mover.seq (v.shiftMover _ _)
  | some z => (D.translate false (z i)).mover.seq
      ((res D).realize.mover.seq (v.shiftMover _ _))

def Paced (U : UFrame I) : Option (I → TimeGroup G) → Prop
  | none => True
  | some z => ∃ r, Pace U z r

variable {D}

def Port.run (a : Port D X) : Option (I → TimeGroup G) → Port D X
  | none => a
  | some z => a.move z

variable (l D)

structure Store where
  form {X : Clear U R} (a : Port D X) : Form (l.under (amber U R X))

variable {l D}

def Store.Suits (p : Store l D) (b : Boat l (amber U R X)) (a : Port D X) : Prop :=
  a.Valid ∧ b.form = p.form a

variable (l D)

structure House (v : Place R) extends Store l D where
  bridge {X : Clear U R} {a : Port D X} {c ζ} {b}
    (_ : a.Valid) (_ : a.c = c) (_ : Paced U ζ) (_ : toStore.Suits b (a.run ζ)) :
    Bridge l.pass (fun i => (shipping D v c ζ i).bundle (a.y i)) b.B
  lawn {X : Clear U R} {b} (_ : toStore.Suits b (.idle D X)) :
    Bridge l.pass (fun i => R.ofN (X.rep i)) b.B

variable {l D} {v : Place R}

namespace House

structure Valid (p : House l D v) : Prop where
  has {X : Clear U R} (a : Port D X) : a.Valid → ∃ b, p.Suits b a
  degree {X : Clear U R} (a : Port D X) : a.Valid →
    ∀ K, (p.form a).d (l.under.sub K) = a.d K
  plus {X Y : Clear U R} (a : Port D X) (b : Port D Y) :
    a.Valid → b.Valid → a.c = b.c →
    p.form (a.plus b) = ((p.form a).bip (p.form b)).reframe (l.under.bipIso ..).symm

  tensor {X Y : Clear U R} (a : Port D X) (b : Port D Y) :
    a.Valid → b.Valid →
    p.form (a.tensor b) = ((p.form a).tensor (p.form b)).reframe (l.under.mul ..)
  unit :
    p.form (.idle D (tUnit _)) = L.unit.form.reframe l.under.unit
  lawn_cut {X : Clear U R} {b} (h : p.Suits b (.idle D X)) (x y) :
    (p.lawn h).Cut x y ↔ b.Covers ((rawPlan U R).sub _ x) y
  lawn_tensor_cut {X Y : Clear U R} {b c} (h : p.Suits b (.idle D X))
      (h' : p.Suits c (.idle D Y)) (x y) :
    ((p.lawn h).tensor (p.lawn h')).Cut x y ↔ (b.tensor c).Covers ((rawPlan U R).sub _ x) y
  relation {X Y : Clear U R} (a : Port D X) (b : Port D Y)
      (ha : a.Valid) (hb : b.Valid) {c} (ea : a.c = c) (eb : b.c = c)
      (f : Mor (amber U R X) (amber U R Y)) :
    ClearCut (X := bip X Y) f.graph → (a.plus b).d f.graph ≠ ⊥ →
    ∃ u : ∀ i, RelA (a.y i).gen (b.y i).gen,
      ∀ {ζ} (hz : Paced U ζ) {r s}
        (h : p.Suits r (a.run ζ)) (k : p.Suits s (b.run ζ)) (g), r.Threads s f g →
        (p.bridge ha ea hz h).Lifts (p.bridge hb eb hz k)
          (fun i => (shipping D v c ζ i).g.relMap (u i)) g

  spectator {X Y P Q : Clear U R} (a : Port D X) (b : Port D Y)
      (ha : a.Valid) (hb : b.Valid) {c} (ea : a.c = c) (eb : b.c = c)
      (f : Mor (amber U R (X ⊗ₒ P)) (amber U R (Y ⊗ₒ Q))) :
    ClearCut (X := bip (X ⊗ₒ P) (Y ⊗ₒ Q)) f.graph →
    ((a.tensor (.idle D P)).plus (b.tensor (.idle D Q))).d f.graph ≠ ⊥ →
    ∃ u : ∀ i, RelA
          ((a.y i).tensor ((res D).F.bundle (P.rep i))).gen
          ((b.y i).tensor ((res D).F.bundle (Q.rep i))).gen,
      ∀ {ζ} (hz : Paced U ζ) {r s r' s'}
        (h : p.Suits r (a.run ζ)) (k : p.Suits s (b.run ζ))
        (h' : p.Suits r' (.idle D P)) (k' : p.Suits s' (.idle D Q))
        (g), (r.tensor r').Threads (s.tensor s') f g →
        ((p.bridge ha ea hz h).tensor (p.lawn h')).Lifts
          ((p.bridge hb eb hz k).tensor (p.lawn k'))
          (fun i => (rotateShip D v c ζ i).rotate _ _ _ _ (u i)) g

end House

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
