module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep
public import OAI.NumberTheory.Langlands.FlagShape.Shape

/-!
# Mosaics of polygons

A polygon works on an interval [lo,hi] of a word, and in one factor.
Read it in its given orientation (forward or backward), reversing
steps in the backward case. Replace each up-step by a down-step via
central translation. We count idle steps (steps in other factors)
as weight-zero steps. If the result has total colength n, the return
condition on this polygon asks that this normalized downward
path go from a lattice L to z L (z the common tag). The resulting
path is given by a flag in the residue of L.

A mosaic covers the path by such polygons. Total central translations
vanish in each factor, so if all the polygons meet their return conditions
then the path is closed. We apply this to profiles without auxiliary panels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type}

/-- An oriented subword in one factor. -/
@[ext]
structure Polygon (w : List (Step n E)) where
  factor : E
  lo : Fin (w.length+1)
  hi : Fin (w.length+1)
  lt : lo < hi
  forward : Bool

variable {w : List (Step n E)}

namespace Polygon

variable (b : Polygon w)

/-- Length including idle steps. -/
def len := b.hi.val - b.lo.val

abbrev Edge := Fin b.len
abbrev Vertex := Fin (b.len+1)

/-- Local edge as global edge. -/
def edge (i : b.Edge) : Fin w.length :=
  ⟨if b.forward then b.lo.val + i.val else b.hi.val - (i.val + 1), by
    have h := i.isLt
    unfold len at h
    split <;> omega⟩

/-- Local vertex as global vertex. -/
def vertex (v : b.Vertex) : Fin (w.length+1) :=
  ⟨if b.forward then b.lo.val + v.val else b.hi.val - v.val, by
    have h := v.isLt
    unfold len at h
    split <;> omega⟩

def Holds (i : Fin w.length) : Prop :=
  b.lo ≤ i.castSucc ∧ i.succ ≤ b.hi

/-- Step in the given orientation. -/
def step (i : b.Edge) : Step n E :=
  if b.forward then w.get (b.edge i) else (w.get (b.edge i)).rev

open Classical in
/-- Shape of the flag (normalized polygon grades). -/
def wt (i : b.Edge) : ℕ :=
  if (b.step i).factor = b.factor then
    if (b.step i).down then (b.step i).rank else n - (b.step i).rank
  else 0

open Classical in
def correction (i : b.Edge) : ℤ :=
  if (b.step i).factor = b.factor ∧ (b.step i).down = false then 1 else 0

/-- Amount added to the exponent in normalizing the polygon. -/
def offset : b.Vertex → ℤ := Fin.partialSum b.correction

end Polygon

namespace Mosaic

open Classical in
/-- Charge in one factor through a vertex. -/
def charge (w : List (Step n E)) (e : E) : Fin (w.length+1) → ℤ :=
  Fin.partialSum fun i => if (w.get i).factor = e then (w.get i).charge else 0

/-- Exponent for vertices not internal to a polygon in this factor. -/
def exponent (w : List (Step n E)) (e : E) (v : Fin (w.length+1)) : ℤ :=
  -charge w e v / n

end Mosaic

/-- A mosaic of rank-one polygons.

We impose no restrictions on interlacing of different factors.
-/
structure Mosaic (w : List (Step n E)) where
  blocks : Finset (Polygon w)
  two_le : 2 ≤ n
  rank : ∀ i, (w.get i).rank = 1
  total : ∀ b ∈ blocks, ∑ i, b.wt i = n
  separate : ∀ b ∈ blocks, ∀ c ∈ blocks, b.factor = c.factor →
    b = c ∨ b.hi ≤ c.lo ∨ c.hi ≤ b.lo
  cover : ∀ i : Fin w.length, ∃ b ∈ blocks, b.factor = (w.get i).factor ∧ b.Holds i
  balance : ∀ e : E, Mosaic.charge w e (Fin.last _) = 0

namespace Mosaic

variable (a : Mosaic w)

abbrev Block := ↥a.blocks

def dim := ∑ b : a.Block, FlagShape.dim b.val.wt

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
