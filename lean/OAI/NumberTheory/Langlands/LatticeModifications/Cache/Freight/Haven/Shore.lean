module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Pillar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-! Concluding journeys on shores. -/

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

variable {D : DGCat.{0}}

abbrev shoreS {σ} {p : x.h.tX.Pencil d σ} {σ'} {p' : y.h.tX.Pencil d σ'}
    {s : x.Stroke p} {s' : y.Stroke p'}
    {l : x.h.Y ⟶ D} {r : y.h.Y ⟶ D} (z : Duet l r)
    (ex : x.t.Eligible) (ey : y.t.Eligible)
    (hi : x.L.b.Regular z.a) (hj : y.L.b.Regular z.b)
    (tx : x.HotTicks p) (ty : y.HotTicks p')
    (k : Perch.Core X) (c : Pillar z.g k s s' x.t.sat y.t.sat) :
    x.t.JourneyS y.t X l r p p' :=
  ⟨k,z,hi.high ex.root,hj.high ey.root,⟨c.dose tx ty⟩⟩

abbrev shoreT {l : x.h.X ⟶ D} {r : y.h.X ⟶ D} (z : Duet l r)
    (hi : x.R.b.Regular z.a) (hj : y.R.b.Regular z.b)
    {p q} (k : Perch.Core X)
    (c : Column (x := x) (y := y) z.g k x.t.sat p y.t.sat q) :
    x.t.JourneyT y.t X l r p q :=
  ⟨k,z,fun v => hi.high v.grown,fun v => hj.high v.grown,⟨c.dose⟩⟩
