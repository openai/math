module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiDefs
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.Torsion

/-! # Tasks for computing cohomology

* `cxOps`: a cochain complex with effective operations.
* `cellSAData`: a cell presented semialgebraically. This makes sense
  in an arbitrary ambient category with a functor to topological spaces.
  One needs semialgebraic descriptions only of the spaces and maps in
  the cell differential.
* `abData`: compute a finitely generated abelian group.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

instance repCxHom (X : Cx.{u}) (Y : Cx.{v}) [∀ i, ERep (X.E i)] [∀ i, ERep (Y.E i)] :
    ERep (X ⟶ₖ Y) :=
  .via Cx.Hom.f

instance (X Y : Cx) [∀ i, ERep (X.E i)] [∀ i, ERep (Y.E i)] :
    ERep (X ⟶ Y) :=
  repCxHom X Y

instance {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) (i : ℤ)
    [ERep (X.E i)] [ERep (Y.E (i-1))] :
    ERep ((Cx.fiber f).E i) :=
  (inferInstance : ERep (X.E i × Y.E (i-1)))


instance (X : Cx) (n i : ℤ) [e : ERep (X.E (i+n))] :
    ERep ((X.shift n).E i) :=
  e

def cxOps (X : Cx) [∀ i, ERep (X.E i)] : ETask :=
  (INPUT i, addGroupOps (X.E i)) ∧ₑ
  (INPUT i j : ℤ, ALL h : i + 1 = j, getE (X.d h))


/-- A list of generators. -/
def abGens (M : Type*) [AddCommGroup M] [ERep M] : ETask :=
  FIND l : List M, AddSubgroup.closure {x | x ∈ l} = ⊤

/-- Data about a finitely generated abelian group: operations, equality,
enumeration, rank, a list of its torsion subgroup and generators. -/
def abData (M : Type*) [AddCommGroup M] [ERep M] : ETask :=
  addGroupOps M ∧ₑ decEqE M ∧ₑ enumerate M ∧ₑ getE (Module.finrank ℤ M) ∧ₑ
    listAll (AddCommGroup.torsion M) ∧ₑ abGens M


open Geo

instance repTopCatHom (X Y : TopCat.{0}) [SACode X] [SACode Y] :
    ERep (X ⟶ Y) :=
  ⟨fun f => esa f⟩

variable {C : Type u} [Category.{v} C]

/-- Represent an integral combination of arrows **after** applying F.
Like any sparse representation, cancellation is allowed. -/
def esaZ (F : C ⥤ TopCat.{0}) {X Y : C} [SACode (F.obj X)] [SACode (F.obj Y)]
    (z : X ⟶ℤ Y) : ETask :=
  getE (ZArrow.mapZ F z)

/-- Semialgebraic presentation of a cell in the realization F. -/
def cellSAData (A : Cell C) (F : C ⥤ TopCat.{0}) [ERep A.ι]
    [∀ i, SACoord (F.obj (A.X i))] [∀ i, SACode (F.obj (A.X i))] : ETask :=
  finData A.ι ∧ₑ
  (INPUT i, spaceData (F.obj (A.X i))) ∧ₑ
  getE A.deg ∧ₑ
  (INPUT i j, esaZ F (A.d i j))

/-- Present a map of cells after applying F. -/
def cellSAMap (F : C ⥤ TopCat.{0}) {A B : Cell C} [ERep A.ι] [ERep B.ι]
    [∀ i, SACode (F.obj (A.X i))] [∀ i, SACode (F.obj (B.X i))]
    (f : A ⟶ B) : ETask :=
  INPUT i j, esaZ F (f.f i j)

/-- Cell(s) with semialgebraic presentation.
`ESACELL C F A B` binds one at a time (avoid capture in C and F). -/
scoped macro "ESACELL " C:term:max ppSpace F:term:max As:(ppSpace ident)+ ", " t:term : term =>
  do As.foldrM (init := t) fun A t =>
    `(ALL ($A:ident : Cell $C) [ERep (Cell.ι $A)]
          [∀ i, SACoord (Functor.obj $F (Cell.X $A i))]
          [∀ i, SACode (Functor.obj $F (Cell.X $A i))],
        cellSAData $A $F ⟶ₑ $t)

end OAI.NumberTheory.Transcendence.Effective
