module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff
public import OAI.NumberTheory.Transcendence.Eff.Search
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-!
# Specifications: effective cells

`CellAPI` gives:

* Enumeration of cells and morphisms; equality of morphisms is
  semidecidable.
* Composition. The generic `CatAPI` then applies (inventory of
  isomorphisms, computing inverses).
* Constructions on cells.

Always over an enumerable noetherian ring for cells of schemes.
For small categories use finite category data.
As in finite-type algebraic geometry, presentations needn't be
canonical, arrows in formal sums can occur with repetitions, etc.

This complements the basic API, which already gives in particular:

* Working via matrix entries; computing sparse matrices (`CellEff.row`).
* Mapping a cell or a morphism by an effective functor (e.g. base change,
  or going from J to schemes via a diagram); mapping along natural
  transformations.

At the end, computations with the `Along` API.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective
open Cell

class CellAPI : Prop where
  ag : AGBasic
  free : FreeAbAPI
  cell : CellEnum
  diagram : DiagCellEnum

  -- Cells of small categories
  idxCells : Can (ECAT J, enumerate (SIdxCell J))
  idxHom : Can (ECAT J, EIDXCELL J A B, enumerate (A ⟶ B))
  idxEq : Can (ECAT J, EIDXCELL J A B, decEqE (A ⟶ B))
  idxComp : Can (ECAT J, EIDXCELL J A B D,
    INPUT (f : A ⟶ B) (g : B ⟶ D), getE (f ≫ g))

  idxEmpty : Can (ECAT J, idxCellData (empty J))
  idxSingle : Can (ECAT J, INPUT X : J, idxCellData (single X))
  idxShift : Can (ECAT J, EIDXCELL J A, INPUT n, idxCellData (A.shift n))
  idxCone : Can (ECAT J, EIDXCELL J A B, INPUT f : A ⟶ B, idxCellData (cone f))
  idxTensor : Can (ECAT I J K, EIDXCELL I A, EIDXCELL J B,
    INPUT F : I × J ⥤ K, idxCellData (tensor F A B))

  -- Cells of schemes
  eq : Can (ERING R, ECELL R A B, semiEqE (A ⟶ B))
  comp : Can (ERING R, ECELL R A B D,
    INPUT (f : A ⟶ B) (g : B ⟶ D), getE (f ≫ g))

  empty : Can (ERING R, cellData (empty (SchFT R)))
  single : Can (ERING R, ESCH R X, cellData (single X))
  shift : Can (ERING R, ECELL R A, INPUT n, cellData (A.shift n))
  cone : Can (ERING R, ECELL R A B, INPUT f : A ⟶ B, cellData (cone f))
  tensor : Can (ERING R, ECAT I J, EIDXCELL I A, EIDXCELL J B,
    EDIAG (I × J) R F, cellData (tensor F A B))
  prod : Can (ERING R, ECELL R A B, cellData (A.prodCell B))

namespace CellAPI

attribute [instance] ag free cell diagram

section
attribute [local irreducible] cellData idxCellData
attribute [effect] idxCells idxHom idxEq idxComp idxEmpty idxSingle idxShift idxCone idxTensor
attribute [effect] eq comp empty single shift cone tensor prod
end

@[effect] alias enumSIndex := CellEnum.index
@[effect] alias cells := CellEnum.cells
@[effect] alias hom := CellEnum.hom

end CellAPI

-- Check basic categories
example [CellAPI] :
    Can (ECAT J, EIDXCELL J A B, enumerate (A ≅ B)) := by
  eff

example [CellAPI] :
    Can (ERING R, ECELL R A B, INPUT e : A ≅ B, getE e.inv) := by
  eff

example [CellAPI] :
    Can (ERING R, ECELL R A B, INPUT f : A ⟶ B, semi (IsIso f)) := by
  eff

example [CellAPI] :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y, cellData (pair f)) := by
  eff

/-! ## Computations along base change -/

namespace AlongEff

local macro "BASE " R:ident ppSpace S:ident ppSpace A:ident ppSpace B:ident ", " t:term : term =>
  `(ALL ($R:ident $S:ident : Type) [CommRing $R] [CommRing $S] [ERep $R]
    ($A:ident : Cell (SchFT $R)) ($B:ident : Cell (SchFT $S)) [CellRep $A] [CellRep $B], $t)

@[effect] lemma hom :
    Can (BASE R S A B, ALL u : Sp R ⟶ Sp S, INPUT f : Along A B u, getE f.hom) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (_, h)
  eff_apply h

@[effect] lemma mk :
    Can (BASE R S A B, ALL u : Sp R ⟶ Sp S,
      INPUT f, getE (Along.mk f : Along A B u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (_, h)
  eff_apply h

@[effect] lemma cast :
    Can (BASE R S A B, ALL u v : Sp R ⟶ Sp S,
      INPUT f : Along A B u, ALL e : u = v, getE (f.cast e)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ (_, h) e
  cases e
  eff_apply h

@[effect] lemma isoBC :
    Can (BASE R S A B, ALL u : Sp R ⟶ Sp S,
      INPUT f : Along A B u, ALL h : f.IsCart, getE h.isoBC) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (_, h) _
  eff_apply h

variable [CellAPI]

@[effect] lemma enum :
    Can (ERING R S, ECELL R A, ECELL S B, INPUT u : Sp R ⟶ Sp S,
      enumerate (Along A B u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ A _ _ B _ _ u
  eff_apply can_enum_surj (A ⟶ B.bch u) (Along A B u) Along.mk (fun f => ⟨f.hom, rfl⟩)
  all_goals eff

@[effect] lemma eq :
    Can (ERING R S, ECELL R A, ECELL S B, INPUT u : Sp R ⟶ Sp S,
      semiEqE (Along A B u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g
  rw [Along.ext_iff]
  eff

@[effect] lemma cart :
    Can (ERING R S, ECELL R A, ECELL S B,
      INPUT (u : Sp R ⟶ Sp S) (f : Along A B u), semi f.IsCart) := by
  unfold Along.IsCart
  eff

@[effect] lemma bc :
    Can (ERING R S, ECELL S B, INPUT u : Sp R ⟶ Sp S, getE (B.bc u)) := by
  unfold Cell.bc
  eff

@[effect] lemma bchIdIso :
    Can (ERING R, ECELL R A, getE A.bchIdIso) := by
  eff_intro _ _ _ _ _ A _ _
  eff_change getE A.bchIdIso.hom
  eff_apply CellEff.row _ _ _ A.bchIdIso.hom (fun i => i) _
    (fun i => (A.bchIdIso_hom_spot i).toRow)
  all_goals eff (full)

@[effect] lemma bchCompIso :
    Can (ERING R S T, ECELL T A,
      INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T) (w : Sp R ⟶ Sp T),
      ALL e, getE (A.bchCompIso u v w e)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ _ u v w e
  eff_change getE (A.bchCompIso u v w e).hom
  eff_apply CellEff.row _ _ _ (A.bchCompIso u v w e).hom (fun i => i) _
    (fun i => (A.bchCompIso_hom_spot u v w e i).toRow)
  all_goals eff (full)

@[effect] lemma lcomp :
    Can (ERING R S, ECELL R A A', ECELL S B, INPUT (u : Sp R ⟶ Sp S)
      (f : Along A B u) (a : A' ⟶ A), getE (f.lcomp a)) := by
  unfold Along.lcomp
  eff

@[effect] lemma rcomp :
    Can (ERING R S, ECELL R A, ECELL S B B', INPUT (u : Sp R ⟶ Sp S)
      (f : Along A B u) (b : B ⟶ B'), getE (f.rcomp b)) := by
  unfold Along.rcomp
  eff

@[effect] lemma vert :
    Can (ERING R, ECELL R A B, INPUT f : A ⟶ B, getE (Along.vert f)) := by
  unfold Along.vert
  eff

@[effect] lemma unvert :
    Can (ERING R, ECELL R A B, INPUT f : Along A B (𝟙 _), getE f.unvert) := by
  unfold Along.unvert
  eff

@[effect] lemma comp' :
    Can (ERING R S T, ECELL R A, ECELL S B, ECELL T D,
      INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T) (w : Sp R ⟶ Sp T)
        (f : Along A B u) (g : Along B D v),
      ALL e, getE (f.comp' g w e)) := by
  unfold Along.comp'
  eff

@[effect] lemma comm :
    Can (ERING R S, ECELL R A A', ECELL S B B',
      INPUT (u : Sp R ⟶ Sp S) (a : A ⟶ A') (b : B ⟶ B')
        (f : Along A B u) (g : Along A' B' u), semi (f.Comm g a b)) := by
  unfold Along.Comm
  eff

@[effect] lemma vertLift :
    Can (ERING R S, ECELL R A A', ECELL S B,
      INPUT (u : Sp R ⟶ Sp S) (f : Along A B u) (a : Along A' B u),
      ALL h : f.IsCart, getE (h.vertLift a)) := by
  unfold Along.IsCart.vertLift
  eff

@[effect] lemma iso :
    Can (ERING R S, ECELL R A A', ECELL S B,
      INPUT (u : Sp R ⟶ Sp S) (f : Along A B u) (g : Along A' B u),
      ALL (h : f.IsCart) (k : g.IsCart), getE (h.iso k)) := by
  unfold Along.IsCart.iso
  eff

@[effect] lemma lift :
    Can (ERING R S T, ECELL R A, ECELL S B, ECELL T D,
      INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T) (w : Sp R ⟶ Sp T)
        (g : Along B D v) (k : Along A D w),
      ALL h : g.IsCart, ALL e, getE (h.lift k u e)) := by
  unfold Along.IsCart.lift
  eff

@[effect] lemma change :
    Can (ERING R S T U, ECELL R A, ECELL S B,
      INPUT (u : Sp R ⟶ Sp S) (i : Sp T ⟶ Sp R) (j : Sp U ⟶ Sp S)
        (z : Sp T ⟶ Sp U) (f : Along A B u),
      ALL e, getE (f.change i j z e)) := by
  unfold Along.change
  eff

@[effect] lemma act :
    Can (ERING R S, ECELL R A, ECELL S B,
      INPUT (u : Sp R ⟶ Sp S) (σ : Sp R ⟶ Sp R) (f : Along A B u),
      ALL h : f.IsCart, ALL e, getE (h.act σ e)) := by
  unfold Along.IsCart.act
  eff

@[effect] lemma mapAlong :
    Can (ERING R S, ECAT J, EIDXCELL J A, EDIAG J R F, EDIAG J S G,
      INPUT (u : Sp R ⟶ Sp S) (η : F ⟶ G ⋙ SFT.baseChangeFunctor u),
      getE (A.mapAlong η)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ η
  eff_change getE (A.mapAlong η).hom
  eff_apply CellEff.row _ _ _ (A.mapAlong η).hom (fun i => i) _
    (fun i => (A.mapAlong_hom_spot η i).toRow)
  all_goals eff (full)

@[effect] lemma cartAlong :
    Can (ERING R S, ECAT J, EIDXCELL J A, EDIAG J R F, EDIAG J S G,
      INPUT (u : Sp R ⟶ Sp S) (c : SFT.CartNat u F G),
      getE (A.cartAlong c)) := by
  unfold Cell.cartAlong
  eff

@[effect] lemma diagCart :
    Can (ERING R S, ECELL R A, ECELL S B,
      INPUT u : Sp R ⟶ Sp S, ALL e : A.ι ≃ B.ι, getE ⇑e ⟶ₑ
      INPUT c, ALL d h, getE (Along.diagCart e c d h : Along A B u)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e _ c d h
  eff_change getE (Along.diagCart e c d h).hom
  eff_apply CellEff.row _ _ _ (Along.diagCart e c d h).hom e _
    (fun i => (Along.diagCart_hom_spot e c d h i).toRow)
  all_goals eff (full)

end AlongEff

end OAI.NumberTheory.Transcendence.Effective
