module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven

/-! Dose criterion on the T side -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Haven
open _root_.CategoryTheory DG

variable {x : Haven K I Z} {y : Haven K J Z}
variable {X : x.h.X ⟶ y.h.X} {k : Perch.Core X}
variable {d : Unit → ℕ}




variable {u : x.R.Fife l H} {u' : y.R.Fife l H}
variable {g : Gate u.tube u'.tube}

structure Column (g : Gate u.tube u'.tube) (k : Perch.Core X)
    (a : x.R.Grain) (p : x.R.Parcel) (b : y.R.Grain) (q : y.R.Parcel) where
  pulse (v : k.J.Obj) : Pulse g (x.pointT u a p (k.map.obj v)) (y.pointT u' b q (k.bend.obj v))
  wire {v w} (e : k.J.edge v w) :
    (pulse v).Move (pulse w) (x.lap (k.map.map e) a p)
      (y.lap (k.bend.peg e) b q) (y.lap (k.bend.num e) b q)

abbrev Column.dose {p q} (c : Column g k x.t.sat p y.t.sat q) : x.t.DoseT y.t g k p q :=
  ⟨c.pulse,c.wire⟩

abbrev Column.shift {a p a' p' b q b' q'}
    (m : Wharf.NudgeT u true a p a' p') (n : Wharf.NudgeT u' true b q b' q')
    (c : Column g k a' p' b' q') :
    Column g k a p b q where
  pulse v := (c.pulse v).adjust (m.slip (x.grow _)) (n.slip (y.grow _))
  wire e := (c.wire e).adjust (m.rides _ _ (x.can_run _))
    (n.rides _ _ (y.can_run _)) (n.rides _ _ (y.can_run _))

