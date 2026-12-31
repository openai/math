module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube

/-! Freight pulse, the boundary certificate in Cache crossings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


open _root_.CategoryTheory Cuisine

variable {T : Type} {l : Filter T} {H : Heart} [Serre.Available.{0}]
variable {I' : Type} {N : Machine I'} {Z : Type}

namespace Tube
variable (a : Tube l H M) (b : Tube l H N)

/-- Raw lease data on each tick. -/
structure Pier (Z : Type) where
  v : Grain M.N
  goal : T → Batch M.N
  enter : ∀ t, Tape M (a.fare v t) (goal t)
  k : ∀ t, Z → Sb (meal a.U a.lamps (goal t))

/-- Standard Pier of a Cube paid by a recipe. -/
abbrev pier (r : Recipe a.U a.lamps Z) (d : Bool)
    (p : Batch M.N) (v : Grain M.N) (cost : T → Qty) : a.Pier Z where
  v := load p v
  goal t := joint d p (a.fare v t)
  enter t := cube d p a.stamp v (a.tick t)
  k t := r.k (cost t) _

variable {a b}

abbrev Pier.cut (p : a.Pier Z) (t : T) (z : Z) :
    Sb ((a.obj p.goal).obj t) :=
  a.via.sub (p.k t z)

/-- Cache pulse across a gate. -/
structure Pulse (g : Gate a b) (p : a.Pier Z) (q : b.Pier Z) where
  iso : a.rate p.v ≅ b.rate q.v
  joint : a.obj p.goal ≅ b.obj q.goal
  entry : a.send p.enter ≫ joint.hom = iso.hom ≫ b.send q.enter
  can : g.Can iso
  earns : ∀ᶠ t in l, ∀ z,
    Mor.push (Germs.rep joint.hom t) (p.cut t z) = q.cut t z

variable {g : Gate a b} {p p' : a.Pier Z} {q q' : b.Pier Z}

/-- Pulse naturality at payload edges, allowing a peg denominator. -/
def Pulse.Move (src : Pulse g p q) (tgt : Pulse g p' q')
    (f : Shoot M p.v p'.v) (peg : Shoot N q.v q.v) (num : Shoot N q.v q'.v) : Prop :=
  IsIso (b.stroke peg) ∧
  b.stroke peg ≫ src.iso.inv ≫ a.stroke f ≫ tgt.iso.hom = b.stroke num
