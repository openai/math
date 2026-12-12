module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Along.Basic

/-!
# Cell data: diagrams, operations, and binders

In addition to cells over R we use cells of diagrams over R.
Here are their representations (`diagCellData`) and an assembly node on enumerability.
Also some representations of cell operations. For example, base change is represented
via the instance for a cell mapped by a functor.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.Transcendence.Effective

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

/-! ## Cells of diagrams -/

class DiagCellRep (A : Cell (J ⥤ SchFT R)) where
  [toIndexRep : ERep A.ι]
  frame (i : A.ι) (j : J) : AGFrame ((A.X i).obj j)

attribute [implicit_reducible] DiagCellRep.toIndexRep DiagCellRep.frame
attribute [instance] DiagCellRep.toIndexRep DiagCellRep.frame

/-- Displayed cell of diagrams. -/
structure DDiagCell (J : Type) [SmallCategory J] (R : Type) [CommRing R] where
  obj : Cell (J ⥤ SchFT R)
  [rep : DiagCellRep obj]

attribute [instance] DDiagCell.rep

@[implicit_reducible] def displayDiagCell (A : Cell (J ⥤ SchFT R)) [DiagCellRep A] :
    DDiagCell J R :=
  { obj := A }

instance : Coe (DDiagCell J R) (Cell (J ⥤ SchFT R)) := ⟨DDiagCell.obj⟩

/-- For enumeration: restrict to simple index representations. -/
structure SDiagCell (J : Type) [SmallCategory J] (R : Type) [CommRing R]
    extends DDiagCell J R where
  simple : SimpleIndex obj.ι

instance : Coe (SDiagCell J R) (DDiagCell J R) := ⟨SDiagCell.toDDiagCell⟩

section

variable [ERep J] [ERep R]

def diagCellData [∀ i j : J, ERep (i ⟶ j)]
    (A : Cell (J ⥤ SchFT R)) [DiagCellRep A] : ETask :=
  finData A.ι ∧ₑ
  (INPUT i, diagramData (A.X i)) ∧ₑ
  getE A.deg ∧ₑ
  getE A.d

instance repDDiagCell [∀ i j : J, ERep (i ⟶ j)] : ERep (DDiagCell J R) :=
  ⟨fun A => diagCellData A.obj⟩

instance repSDiagCell [∀ i j : J, ERep (i ⟶ j)] : ERep (SDiagCell J R) :=
  .via SDiagCell.toDDiagCell

variable {A B : Cell (J ⥤ SchFT R)} [DiagCellRep A] [DiagCellRep B]

instance repDiagCellHom : ERep (A ⟶ B) :=
  .via Cell.Hom.f

instance repDiagCellHom' : ERep (Cell.Hom A B) :=
  repDiagCellHom

instance repDiagCellIso : ERep (A ≅ B) :=
  .via Iso.hom

end

lemma DiagCellRep.exists_simple_of_frames (A : Cell (J ⥤ SchFT R))
    (h : ∀ i j, Nonempty (AGFrame ((A.X i).obj j))) :
    ∃ _r : DiagCellRep A, SimpleIndex A.ι := by
  obtain ⟨r, hr⟩ := SimpleIndex.exists_rep A.ι
  exact ⟨{ frame := fun i j => (h i j).some }, hr⟩

class DiagCellEnum : Prop where
  simple {J : Type} [SmallCategory J] {R : Type} [CommRing R] [IsNoetherianRing R]
    (A : Cell (J ⥤ SchFT R)) :
    ∃ _r : DiagCellRep A, SimpleIndex A.ι
  cells : Can (ALL
    (J : Type) [SmallCategory J] [ERep J] [∀ i j : J, ERep (i ⟶ j)]
    (R : Type) [CommRing R] [IsNoetherianRing R] [ERep R],
    finCatData J ⟶ₑ enumRing R ⟶ₑ enumerate (SDiagCell J R))
  hom : Can (ALL
    (J : Type) [SmallCategory J] [ERep J] [∀ i j : J, ERep (i ⟶ j)]
    (R : Type) [CommRing R] [IsNoetherianRing R] [ERep R]
    (A B : Cell (J ⥤ SchFT R)) [DiagCellRep A] [DiagCellRep B],
    finCatData J ⟶ₑ enumRing R ⟶ₑ diagCellData A ⟶ₑ diagCellData B ⟶ₑ enumerate (A ⟶ B))

lemma SDiagCell.surj [DiagCellEnum] [IsNoetherianRing R] (A : Cell (J ⥤ SchFT R)) :
    ∃ B : SDiagCell J R, B.obj = A := by
  obtain ⟨r, hr⟩ := DiagCellEnum.simple A
  exact ⟨{ obj := A, simple := hr }, rfl⟩

/-! ## Instances for standard cell constructions -/

namespace CellRep

variable {A B : Cell (SchFT R)}

instance empty : CellRep (Cell.empty (SchFT R)) where
  toIndexRep := repEmpty
  frame i := Empty.elim i

instance single (X : SchFT R) [fr : AGFrame X] : CellRep (Cell.single X) where
  toIndexRep := repPUnit
  frame _ := fr

instance shift [CellRep A] (n : ℤ) : CellRep (A.shift n) where
  toIndexRep := (inferInstance : ERep A.ι)
  frame i := (inferInstance : AGFrame (A.X i))

instance cone [CellRep A] [CellRep B] (f : A ⟶ B) : CellRep (Cell.cone f) where
  toIndexRep := (inferInstance : ERep (A.ι ⊕ B.ι))
  frame := Sum.rec
    (fun i => (inferInstance : AGFrame (A.X i)))
    (fun i => (inferInstance : AGFrame (B.X i)))

instance map {C : Type*} [Category* C] (A : Cell C) (F : C ⥤ SchFT R)
    [r : ERep A.ι] [fr : ∀ i, AGFrame (F.obj (A.X i))] : CellRep (A.map F) where
  toIndexRep := r
  frame i := fr i

end CellRep

namespace DiagCellRep

variable {A B : Cell (J ⥤ SchFT R)}

instance empty : DiagCellRep (Cell.empty (J ⥤ SchFT R)) where
  toIndexRep := repEmpty
  frame i := Empty.elim i

instance single (X : J ⥤ SchFT R) [fr : ∀ j, AGFrame (X.obj j)] :
    DiagCellRep (Cell.single X) where
  toIndexRep := repPUnit
  frame _ j := fr j

instance shift [DiagCellRep A] (n : ℤ) : DiagCellRep (A.shift n) where
  toIndexRep := (inferInstance : ERep A.ι)
  frame i j := (inferInstance : AGFrame ((A.X i).obj j))

instance cone [DiagCellRep A] [DiagCellRep B] (f : A ⟶ B) : DiagCellRep (Cell.cone f) where
  toIndexRep := (inferInstance : ERep (A.ι ⊕ B.ι))
  frame := Sum.rec
    (fun i j => (inferInstance : AGFrame ((A.X i).obj j)))
    (fun i j => (inferInstance : AGFrame ((B.X i).obj j)))

instance map {C : Type*} [Category* C] (A : Cell C) (F : C ⥤ J ⥤ SchFT R)
    [r : ERep A.ι] [fr : ∀ i j, AGFrame ((F.obj (A.X i)).obj j)] :
    DiagCellRep (A.map F) where
  toIndexRep := r
  frame i j := fr i j

end DiagCellRep

instance {S : Type} [CommRing S] [ERep R]
    (A : Cell (SchFT R)) [CellRep A] (B : Cell (SchFT S)) [CellRep B]
    (u : Sp R ⟶ Sp S) :
    ERep (Cell.Along A B u) :=
  .via Cell.Along.hom

/-! ## Binders

As with `ESCH`, one can bind multiple cells left-to-right.
-/

/-- Cell(s) over R; `eff_intro A _ _`. -/
scoped macro "ECELL " R:term:max As:(ppSpace ident)+ ", " t:term : term => do
  As.foldrM (init := t) fun A t =>
    `(ALL ($A:ident : Cell (SchFT $R)) [CellRep $A], cellData $A ⟶ₑ $t)

/-- Cell(s) of diagrams over R; `eff_intro A _ _`. -/
scoped macro "EDIAGCELL " J:term:max ppSpace R:term:max As:(ppSpace ident)+ ", " t:term :
    term => do
  As.foldrM (init := t) fun A t =>
    `(ALL ($A:ident : Cell ($J ⥤ SchFT $R)) [DiagCellRep $A], diagCellData $A ⟶ₑ $t)

end OAI.NumberTheory.Transcendence.Effective
