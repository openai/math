module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Rep
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic
public import OAI.NumberTheory.Transcendence.Eff.MoreData
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Cell complexes by finite data

This file is just the representations and some specs for effective procedures.
It doesn't require any effective AG as an input theorem.

For the period algorithm the base ring of interest is primarily a number field.
We state the API more generally for a noetherian ring with effective generators and
relations (elements enumerable with semidecidable equality).

* `CellRep A` gives A a frame at each vertex, and a representation of its index type.
* `cellData A` is the task of effectively presenting A in this framing.
* Morphisms with their representation: `getE f`.

Index representations are arbitrary; `cellData` asks for a finite list and decidable
equality. For searches we also have `SCell R` where index representations just use
natural number labels. Matrix entries can be given with repetitions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.Transcendence.Effective

/-- The given combination need not be collected. -/
instance repFreeAbelianGroup {α : Type*} [ERep α] : ERep (FreeAbelianGroup α) :=
  .via FreeAbelianGroup.toFinsupp

variable {R : Type} [CommRing R]

class CellRep (A : Cell (SchFT R)) where
  [toIndexRep : ERep A.ι]
  frame (i : A.ι) : AGFrame (A.X i)

attribute [implicit_reducible] CellRep.toIndexRep CellRep.frame
attribute [instance] CellRep.toIndexRep CellRep.frame

/-- Displayed cell. -/
structure DCell (R : Type) [CommRing R] where
  obj : Cell (SchFT R)
  [rep : CellRep obj]

attribute [instance] DCell.rep

@[implicit_reducible] def displayCell (A : Cell (SchFT R)) [CellRep A] : DCell R :=
  { obj := A }

instance : Coe (DCell R) (Cell (SchFT R)) := ⟨DCell.obj⟩

def SimpleIndex (ι : Type) [r : ERep ι] : Prop :=
  ∃ n : ℕ, ∃ e : ι ≃ Fin n, r = ERep.via e

lemma SimpleIndex.exists_rep (ι : Type) [Finite ι] :
    ∃ _r : ERep ι, SimpleIndex ι := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨.via e, n, e, rfl⟩

/-- For enumeration: restrict to index types represented on [0,n). -/
structure SCell (R : Type) [CommRing R] extends DCell R where
  simple : SimpleIndex obj.ι

instance : Coe (SCell R) (DCell R) := ⟨SCell.toDCell⟩

section
variable [ERep R]

def cellData (A : Cell (SchFT R)) [CellRep A] : ETask :=
  finData A.ι ∧ₑ
  (INPUT i, schemeData (A.X i)) ∧ₑ
  getE A.deg ∧ₑ
  getE A.d

instance repDCell : ERep (DCell R) :=
  ⟨fun A => cellData A.obj⟩

instance repSCell : ERep (SCell R) :=
  .via SCell.toDCell

instance repCellHom {A B : Cell (SchFT R)} [CellRep A] [CellRep B] :
    ERep (A ⟶ B) :=
  .via Cell.Hom.f

instance repCellHom' {A B : Cell (SchFT R)} [CellRep A] [CellRep B] :
    ERep (Cell.Hom A B) :=
  repCellHom

instance repCellIso {A B : Cell (SchFT R)} [CellRep A] [CellRep B] :
    ERep (A ≅ B) :=
  .via Iso.hom

end

/-- Packaged simple finite index type, for searches over finite types.
Specify tasks uniform in this type via `INPUT i : SIndex, ...`.
Searchable by effectiveness over all copies of `Fin n` at once.
-/
structure SIndex where
  ty : Type
  [fintype : Fintype ty]
  [rep : ERep ty]
  simple : SimpleIndex ty

attribute [instance] SIndex.fintype SIndex.rep

instance : CoeSort SIndex Type := ⟨SIndex.ty⟩

instance : ERep SIndex :=
  ⟨fun i => finData i⟩

def SIndex.fin (n : ℕ) : SIndex :=
  { ty := Fin n, simple := ⟨n, .refl _, rfl⟩ }

lemma SIndex.exists_ty (α : Type) [Fintype α] : ∃ i : SIndex, i.ty = α := by
  obtain ⟨r, h⟩ := SimpleIndex.exists_rep α
  exact ⟨{ ty := α, simple := h }, rfl⟩

/-! ### Existence of a display -/

lemma CellRep.exists_simple_of_frames (A : Cell (SchFT R))
    (h : ∀ i, Nonempty (AGFrame (A.X i))) :
    ∃ _r : CellRep A, SimpleIndex A.ι := by
  obtain ⟨r, hr⟩ := SimpleIndex.exists_rep A.ι
  exact ⟨{ frame := fun i => (h i).some }, hr⟩

/-- Small assembly interface: every cell has a display among those
we can enumerate. The rest of the algorithmic API can be separate. -/
class CellEnum : Prop where
  index : Can (enumerate SIndex)
  simple {R : Type} [CommRing R] [IsNoetherianRing R] (A : Cell (SchFT R)) :
    ∃ _r : CellRep A, SimpleIndex A.ι
  cells : Can (ALL (R : Type) [CommRing R] [IsNoetherianRing R] [ERep R],
    enumRing R ⟶ₑ enumerate (SCell R))
  hom : Can (ALL (R : Type) [CommRing R] [IsNoetherianRing R] [ERep R]
    (A B : Cell (SchFT R)) [CellRep A] [CellRep B],
    enumRing R ⟶ₑ cellData A ⟶ₑ cellData B ⟶ₑ enumerate (A ⟶ B))

lemma SCell.surj [CellEnum] [IsNoetherianRing R] (A : Cell (SchFT R)) :
    ∃ B : SCell R, B.obj = A := by
  obtain ⟨r, hr⟩ := CellEnum.simple A
  exact ⟨{ obj := A, simple := hr }, rfl⟩

end OAI.NumberTheory.Transcendence.Effective
