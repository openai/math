module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Segments and meshes for Frobenius incidence

Coordinate `s = -log(radius)`. A side is a rectangular region; its data
does not include the width, order or degree. Cells of the mesh may be
indexed by any (finite) type. All labels use the same cells.

Use raw endpoints with positivity a separate condition, so intervals can
be defined by formulas without proof obligations. `I ≤ J` means I lies
inside J (comparison of endpoints; equivalent to inclusion when I is not
empty).

MS: e.g., Theorem gn:thm:graph.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

@[ext] structure Seg where
  lo : ℝ
  hi : ℝ
  deriving Inhabited

namespace Seg

instance : LE Seg := ⟨fun I J => J.lo ≤ I.lo ∧ I.hi ≤ J.hi⟩

instance : PartialOrder Seg where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Seg.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

instance : Membership ℝ Seg := ⟨fun I s => I.lo ≤ s ∧ s < I.hi⟩

variable (I : Seg)

def Pos : Prop := I.lo < I.hi
def span : ℝ := I.hi - I.lo
def set : Set ℝ := Set.Ico I.lo I.hi
def shift (t : ℝ) : Seg := ⟨I.lo + t, I.hi + t⟩

/-- Vertical length in unit order. -/
def cost : ℝ := Real.exp I.hi - Real.exp I.lo

/-- Representative: log of the average inverse radius. -/
def rep : ℝ := Real.log (I.cost / I.span)

/-- `I.Hit J`: nonempty intersection. -/
def Hit (J : Seg) : Prop := ∃ s, s ∈ I ∧ s ∈ J

/-- Interval uncut by `x`. -/
def Clear (x : ℝ) : Prop := x ≤ I.lo ∨ I.hi ≤ x

variable {ι : Type*}

structure Partition (cell : ι → Seg) : Prop where
  pos (i) : (cell i).Pos
  le (i) : cell i ≤ I
  cover {s : ℝ} : s ∈ I → ∃ i, s ∈ cell i
  unique {i j : ι} : (cell i).Hit (cell j) → i = j

def endpoints : Finset ℝ := {I.lo, I.hi}

open Classical in
/-- Canonical subdivision at a finite cut set. -/
def cells (cuts : Finset ℝ) : Finset Seg :=
  let ends := I.endpoints ∪ cuts
  (ends.biUnion fun x => ends.image fun y => (⟨x, y⟩ : Seg)).filter fun J =>
    J.Pos ∧ J ≤ I ∧ ∀ s ∈ cuts, J.Clear s

end Seg

/-- A side: slope interval times a set of labels. -/
@[ext] structure Side (L : Type*) where
  I : Seg
  S : Finset L

variable {L ι : Type*}

namespace Side

variable (R : Side L)

structure Good : Prop where
  pos : R.I.Pos
  labels : R.S.Nonempty

def density : ℝ := R.S.card / (Nat.card L : ℝ)
def horiz : ℝ := R.I.span * R.density
def vert : ℝ := R.I.cost * R.density

def lowOrd (d : ℝ) : ℝ := d / R.vert
def highOrd (H : ℝ) : ℝ := H / R.horiz

end Side

@[ext] structure Meshed (L ι : Type*) extends Side L where
  cell : ι → Seg

def Side.mesh (R : Side L) (cuts : Finset ℝ) : Meshed L ↥(R.I.cells cuts) :=
  ⟨R, Subtype.val⟩

namespace Meshed

variable (Q : Meshed L ι)

abbrev Vert := ι × ↥Q.S

def seg (z : Q.Vert) : Seg := Q.cell z.1
def label (z : Q.Vert) : L := z.2.1

structure Good : Prop extends Q.toSide.Good where
  partition : Q.I.Partition Q.cell

def Fine (η : ℝ) : Prop := ∀ i, (Q.cell i).span ≤ η

/-- All cells uncut by `t`. -/
def Clear (t : ℝ) : Prop := ∀ i, (Q.cell i).Clear t

/-- Weight of a low vertex in a box of volume `vol`. -/
def lowMass (vol : ℝ) (z : Q.Vert) : ℝ :=
  vol * ((Q.seg z).cost / Q.I.cost) / Q.S.card

/-- Weight of a high vertex in a box of volume `vol`. -/
def highMass (vol : ℝ) (z : Q.Vert) : ℝ :=
  vol * ((Q.seg z).span / Q.I.span) / Q.S.card

end Meshed

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
