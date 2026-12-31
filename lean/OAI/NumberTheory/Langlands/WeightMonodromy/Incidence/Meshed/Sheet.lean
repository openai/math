module

public import OAI.NumberTheory.Langlands.PhaseData.Regular
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mesh

/-!
# Slots and pieces

A high side for sparse incidence is an ordinary `Meshed` side (on upstairs labels)
with `Sheet` regularity. Its `Vert` vertices are also called **slots**: the cell-label
pairs indexing individual jets. **Pieces** are cell-row pairs; they index stacks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed

variable {G ι : Type*} (Q : Meshed G ι) (P : PhaseData G)

/-- Hypotheses for packing on a slab. Slot order is `highOrd`. -/
structure Sheet (f k : ℕ) : Prop extends good : Q.Good where
  fine : Q.Fine (1 / 10)
  span_eq : Q.I.span = f * P.L
  regular : P.Regular Q.S f k

/-- One cell, one inertia stack (nonempty). -/
abbrev Piece := ι × ↥(P.rows Q.S)

/-- Group slots by pieces. -/
def pieceOf (z : Q.Vert) : Q.Piece P :=
  (z.1, ⟨P.row z.2, P.row_mem_rows z.2.property⟩)

/-- Band of one slot. -/
def slotBand (z : Q.Vert) : Band G :=
  Band.one (Q.label z) (Q.seg z).lo (Q.seg z).hi

/-- Band of one stack. -/
def pieceBand (i : Q.Piece P) : Band G :=
  (Band.Ico (Q.cell i.1).lo (Q.cell i.1).hi).onLabels ↑(P.fiber Q.S i.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed
