module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tile

/-!
# Tags, debts and value at one raw index

A Desk stores cost and currency. A Reed adds tags indexed by
label (possibly times scores).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped BigOperators Classical
open Filter
open scoped Ac
open Depths

variable {C : Ac} [Abel C]

structure Desk (C : Ac) [Abel C] where
  obj : C
  cost : Sb obj
  unit : ℝ

structure Reed (C : Ac) [Abel C] (α : Type) extends Desk C where
  tag : α → Sb obj

def Desk.reed {α : Type} (d : Desk C) (t : α → Sb d.obj) : Reed C α :=
  { toDesk := d, tag := t }

/-- A scored reed. -/
structure Bow (C : Ac) [Abel C] (L κ : Type) extends Desk C where
  tag : L → (κ → ℝ) → Sb obj

structure Tempo where
  w : ℝ
  x : ℝ
  y : ℝ

def Tempo.H (b : Tempo) := b.x + b.y + b.w

structure Tempo.Valid (b : Tempo) : Prop where
  w : 0 < b.w
  x : 0 ≤ b.x
  y : 0 ≤ b.y

variable {α L κ : Type}

def Bow.refrain (r : Bow C L κ) : Reed C L :=
  r.toDesk.reed fun l => r.tag l 0

variable [TauDepth C]

structure Reed.Valid (r : Reed C α) (H : ℝ) : Prop where
  unit : 0 < r.unit
  killed (a) : Killed H (r.tag a).obj

structure Bow.Valid (r : Bow C L κ) (H : ℝ) : Prop where
  unit : 0 < r.unit
  killed (l s) : Killed H (r.tag l s).obj
  anti (l) : Antitone (r.tag l)

def tail (s : ℝ) {X : C} (x : Sb X) := (tau s X).push x

variable [Measured C] [Fintype L]

def Reed.usable (r : Reed C L) (w a : ℝ) :=
  gap (Finset.univ.sup fun l => tail a (r.tag l)) r.cost / (Fintype.card L * (r.unit * w))

def Reed.loose (r : Reed C L) (w a : ℝ) :=
  𝔼 l, gap (tail a (r.tag l)) r.cost / (r.unit * w)

def Bow.solo (r : Bow C L κ) (w a : ℝ) (P : Finset (κ → ℝ)) (s : κ → ℝ) (l : L) :=
  gap (tail a (r.tag l s)) (r.cost ⊔ P.sup fun t => tail a (r.tag l t)) / (r.unit * w)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
