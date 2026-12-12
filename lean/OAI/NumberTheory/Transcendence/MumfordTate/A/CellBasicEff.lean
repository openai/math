module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FreeAbAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.DiagramAPI

/-!
# Cell data: basic rules

The data tasks are:

* `idxCellData A` for cells of a small category J (say a cube);
* `cellData A` for cells of schemes.

Also see `diagCellData` (cells of diagrams of schemes).
In all cases the representation of a morphism, thus also an iso, is
matrix entry by matrix entry (`repCellHomAny`).

Here we give some basic rules (introduction/elimination, not needing
much of a library of effective operations). For the rest (enumeration,
algebraic and geometric operations), see `CellAPI`.

As always, take care to use matching representations including on
indices; avoid introducing local instances that could conflict with
others (e.g., telling Lean to use a nonstandard representation on
some type definitionally equal to `Unit`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.Transcendence.Effective
open Cell

/-! ## Representations -/

instance (priority := low) repCellHomAny {C : Type*} [Category* C] (A B : Cell C)
    [ERep A.ι] [ERep B.ι] [∀ i j, ERep (A.X i ⟶ B.X j)] : ERep (A ⟶ B) :=
  .via Hom.f

instance (priority := low) repCellHomAny' {C : Type*} [Category* C] (A B : Cell C)
    [ERep A.ι] [ERep B.ι] [∀ i j, ERep (A.X i ⟶ B.X j)] : ERep (Cell.Hom A B) :=
  repCellHomAny A B

local instance repShiftedArrow {C : Type*} [Category* C] {A B : Cell C}
    [∀ i j, ERep (A.X i ⟶ B.X j)] {n : ℤ} (i : (A.shift n).ι) (j : (B.shift n).ι) :
    ERep ((A.shift n).X i ⟶ (B.shift n).X j) :=
  inferInstanceAs (ERep (A.X i ⟶ B.X j))

local instance repSingleArrow {C : Type*} [Category* C] {X Y : C} [ERep (X ⟶ Y)]
    (i : (Cell.single X).ι) (j : (Cell.single Y).ι) :
    ERep ((Cell.single X).X i ⟶ (Cell.single Y).X j) :=
  inferInstanceAs (ERep (X ⟶ Y))

local instance repMappedArrow {C D : Type*} [Category* C] [Category* D]
    {A B : Cell C} {F G : C ⥤ D}
    [∀ i j, ERep (F.obj (A.X i) ⟶ G.obj (B.X j))]
    (i : (A.map F).ι) (j : (B.map G).ι) :
    ERep ((A.map F).X i ⟶ (B.map G).X j) :=
  inferInstanceAs (ERep (F.obj (A.X i) ⟶ G.obj (B.X j)))

variable {J : Type} [SmallCategory J]

/-- Displayed cell of a small category. -/
structure DIdxCell (J : Type) [SmallCategory J] where
  obj : Cell J
  [rep : ERep obj.ι]

attribute [instance] DIdxCell.rep

instance : Coe (DIdxCell J) (Cell J) := ⟨DIdxCell.obj⟩

/-- For enumeration: names of indices on [0,n). -/
structure SIdxCell (J : Type) [SmallCategory J] extends DIdxCell J where
  simple : SimpleIndex obj.ι

instance : Coe (SIdxCell J) (DIdxCell J) := ⟨SIdxCell.toDIdxCell⟩

lemma SIdxCell.surj (A : Cell J) : ∃ B : SIdxCell J, B.obj = A := by
  obtain ⟨r, hr⟩ := SimpleIndex.exists_rep A.ι
  exact ⟨{ obj := A, simple := hr }, rfl⟩

section
variable [ERep J] [∀ i j : J, ERep (i ⟶ j)]

/-- The data of a cell in the small category J. -/
def idxCellData (A : Cell J) [ERep A.ι] : ETask :=
  finData A.ι ∧ₑ getE A.X ∧ₑ getE A.deg ∧ₑ getE A.d

instance : ERep (DIdxCell J) := ⟨fun A => idxCellData A.obj⟩
instance : ERep (SIdxCell J) := .via SIdxCell.toDIdxCell

end

/-- Cell(s) of J; `eff_intro A _ _`. -/
scoped macro "EIDXCELL " J:term:max As:(ppSpace ident)+ ", " t:term : term => do
  As.foldrM (init := t) fun A t =>
    `(ALL ($A:ident : Cell $J) [ERep (Cell.ι $A)], idxCellData $A ⟶ₑ $t)

section
-- Low priority since explicit display classes such as CellRep should take precedence.
variable {C : Type*} [Category* C] {D : Type*} [Category* D]

instance (priority := low) repEmptyIdx : ERep (empty C).ι :=
  repEmpty

instance (priority := low) repSingleIdx (X : C) : ERep (single X).ι :=
  repPUnit

instance (priority := low) repShiftIdx (A : Cell C) [r : ERep A.ι] (n : ℤ) :
    ERep (A.shift n).ι := r

instance (priority := low) repConeIdx (A B : Cell C) [ERep A.ι] [ERep B.ι] (f : A ⟶ B) :
    ERep (cone f).ι := (inferInstance : ERep (A.ι ⊕ B.ι))

instance (priority := low) repMapIdx (A : Cell C) [r : ERep A.ι] (F : C ⥤ D) :
    ERep (A.map F).ι := r

instance (priority := low) repTensorIdx {E : Type*} [Category* E]
    (A : Cell C) [ERep A.ι] (B : Cell D) [ERep B.ι] (F : C × D ⥤ E) :
    ERep (tensor F A B).ι := (inferInstance : ERep (A.ι × B.ι))
end

variable {R : Type} [CommRing R]

instance CellRep.tensor {C : Type*} [Category* C] {D : Type*} [Category* D]
    (A : Cell C) [ERep A.ι] (B : Cell D) [ERep B.ι]
    (F : C × D ⥤ SchFT R)
    [fr : ∀ i j, AGFrame (F.obj (A.X i, B.X j))] :
    CellRep (tensor F A B) where
  toIndexRep := repTensorIdx A B F
  frame ij := fr ij.1 ij.2

instance CellRep.raw (ι : Type) [Fintype ι] [r : ERep ι]
    (deg) (X : ι → SchFT R) [fr : ∀ i, AGFrame (X i)] (d) (h) (h') :
    CellRep (Cell.mk ι deg X d h h') where
  toIndexRep := r
  frame i := fr i

/-! ## Display rules -/

namespace CellEff

local macro "RING " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

lemma cell_data :
    Can (RING R, INPUT A : DCell R, cellData A.obj) := by
  eff_intro _ _ _ (A, h)
  eff_apply h

@[effect] lemma display_cell :
    Can (RING R, ECELL R A, getE (displayCell A)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h

@[effect] lemma dcell_mk :
    Can (RING R, ECELL R A, getE (DCell.mk A)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h

@[effect] lemma scell_mk :
    Can (RING R, INPUT A : DCell R, ALL h, getE (SCell.mk A h)) := by
  eff_intro _ _ _ (A, h) _
  eff_apply h

@[effect] lemma scell_toDCell :
    Can (RING R, INPUT A : SCell R, getE A.toDCell) := by
  eff_intro _ _ _ (A, h)
  eff_apply h

lemma mk_cellData :
    Can (RING R, ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
      ALL (X : ι → SchFT R) [∀ i, AGFrame (X i)],
      (INPUT i, schemeData (X i)) ⟶ₑ
      INPUT deg d, ALL h h', cellData (Cell.mk ι deg X d h h')) := by
  eff_intro _ _ _ _ _ _ a _ _ b (_, c) (_, d) _ _
  eff_split
  · eff_apply a
  eff_split
  · eff_apply b
  eff_split
  · eff_apply c
  · eff_apply d

local macro "CAT0 " J:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)], $t)

lemma idxCell_data :
    Can (CAT0 J, INPUT A : DIdxCell J, idxCellData A.obj) := by
  eff_intro _ _ _ _ (A, h)
  eff_apply h

@[effect] lemma didxCell_mk :
    Can (CAT0 J, EIDXCELL J A, getE (DIdxCell.mk A)) := by
  eff_intro _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma sidxCell_mk :
    Can (CAT0 J, INPUT A : DIdxCell J, ALL h, getE (SIdxCell.mk A h)) := by
  eff_intro _ _ _ _ (A, h) _
  eff_apply h

@[effect] lemma sidxCell_toDIdxCell :
    Can (CAT0 J, INPUT A : SIdxCell J, getE A.toDIdxCell) := by
  eff_intro _ _ _ _ (A, h)
  eff_apply h

lemma mk_idxCellData :
    Can (CAT0 J, ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ
      INPUT (X : ι → J), INPUT deg d, ALL h h', idxCellData (Cell.mk ι deg X d h h')) := by
  eff_intro _ _ _ _ _ _ _ a (_, b) (_, c) (_, d) _ _
  eff_split
  · eff_apply a
  eff_split
  · eff_apply b
  eff_split
  · eff_apply c
  · eff_apply d

@[effect] lemma sindex_finData :
    Can (INPUT i : SIndex, finData i) := by
  eff_intro (i, h)
  eff_apply h

@[effect] lemma sindex_mk :
    Can (ALL (ι : Type) [Fintype ι] [ERep ι] (h : SimpleIndex ι),
      finData ι ⟶ₑ getE (SIndex.mk ι h)) := by
  eff_intro _ _ _ _ a
  eff_apply a

-- If every cellData rule were automatically registered for every field,
-- even the index-set equality test (finData component), search through rules
-- could become costly due to pervasive possible definitional equalities of
-- such index types. So we stop each rule at cellData, and add a projection rule.
section
attribute [local irreducible] cellData idxCellData
attribute [effect] cell_data mk_cellData idxCell_data mk_idxCellData
end

@[effect low] lemma cell_project :
    Can (RING R, ECELL R A,
      finData A.ι ∧ₑ (INPUT i, schemeData (A.X i)) ∧ₑ getE A.deg ∧ₑ getE A.d) := by
  eff_intro _ _ _ _ _ h
  eff_apply h

@[effect low] lemma idxCell_project :
    Can (CAT0 J, EIDXCELL J A,
      finData A.ι ∧ₑ getE A.X ∧ₑ getE A.deg ∧ₑ getE A.d) := by
  eff_intro _ _ _ _ _ _ h
  eff_apply h

/-! ## Morphisms -/

@[effect] lemma mk_hom :
    Can (ALL (C : Type*) [Category* C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)],
      INPUT f, ALL h h', getE (Cell.Hom.mk f h h' : A ⟶ B)) := by
  eff_intro _ _ _ _ _ _ _ (_, a) _ _
  eff_apply a

@[effect] lemma f :
    Can (ALL (C : Type*) [Category* C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)],
      INPUT f : A ⟶ B, getE f.f) := by
  eff_intro _ _ _ _ _ _ _ (_, a)
  eff_apply a

@[effect] lemma shiftMap :
    Can (ALL (C : Type*) [Category* C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)],
      INPUT f : A ⟶ B, ALL n, getE (shiftMap f n)) := by
  eff_intro _ _ _ _ _ _ _ (_, a) _
  eff_apply a

@[effect] lemma singleZ :
    Can (ALL (C : Type*) [Category* C] (X Y : C) [ERep (X ⟶ Y)],
      INPUT f : X ⟶ℤ Y, getE (singleZ f)) := by
  eff_intro _ _ _ _ _ (_, a) _ _
  eff_apply a

@[effect] lemma singleMap [FreeAbAPI] :
    Can (ALL (C : Type*) [Category.{0} C] (X Y : C) [ERep (X ⟶ Y)],
      INPUT f : X ⟶ Y, getE (singleMap f)) := by
  unfold Cell.singleMap
  eff

@[effect] lemma mapMap [FreeAbAPI] :
    Can (ALL (C : Type*) [Category.{0} C] (D : Type*) [Category.{0} D]
        (F : C ⥤ D) (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)]
        [∀ i j, ERep (F.obj (A.X i) ⟶ F.obj (B.X j))],
      (INPUT (i : A.ι) (j : B.ι) (a : A.X i ⟶ B.X j), getE (F.map a)) ⟶ₑ
      INPUT f : A ⟶ B, getE (mapMap F f)) := by
  eff_intro _ _ _ _ F _ _ _ _ _ _ _ f i j
  eff_change getE (ZArrow.mapZ F (f.f i j))
  eff

@[effect] lemma hom_ops [FreeAbAPI] :
    Can (ALL (C : Type*) [Category.{0} C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)],
      addGroupOps (A ⟶ B)) := by
  eff_intro _ _ A B _ _ _
  eff_split
  · eff_split
    · eff_intro i j
      eff_change getE (0 : A.X i ⟶ℤ B.X j)
      eff
    · eff_intro f g i j
      eff_change getE (f.f i j + g.f i j)
      eff
  · eff_intro f i j
    eff_change getE (-f.f i j)
    eff

variable [FreeAbAPI]

/-- Manual rule for row-sparse morphisms, e.g. via spot lemmas. -/
lemma row :
    Can (ALL (C : Type*) [Category.{0} C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)] (f : A ⟶ B),
      INPUT (j : A.ι → B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (j i)),
      ALL (_ : ∀ i, f.Row i (j i) (a i)), decEqE B.ι ⟶ₑ getE f) := by
  eff_intro _ _ _ _ _ _ _ f j a h _ i k
  eff_cases e : k = j i
  · eff
  · subst k
    rw [(h i).eq]
    eff
  · rw [(h i).off _ e]
    eff

@[effect] lemma diag :
    Can (ALL (C : Type*) [Category.{0} C] (A B : Cell C) [ERep A.ι] [ERep B.ι]
        [∀ i j, ERep (A.X i ⟶ B.X j)] (e : A.ι ≃ B.ι),
      decEqE B.ι ⟶ₑ getE ⇑e ⟶ₑ
      INPUT a, ALL h h', getE (diag e a h h' : A ⟶ B)) := by
  eff_intro C _ A B _ _ _ e _ _ a h h'
  eff_apply row C A B _ e a (diag_row e a h h') <;> eff

@[effect] lemma delta :
    Can (ALL (C : Type*) [Category.{0} C] (ι : Type) [ERep ι] (X : ι → C)
        [∀ i j, ERep (X i ⟶ X j)],
      decEqE ι ⟶ₑ (INPUT i, getE (𝟙 (X i))) ⟶ₑ
      INPUT i j, getE (ZArrow.delta X i j)) := by
  eff_intro _ _ _ _ _ _ _ _ i j
  eff_cases h : i = j
  · eff
  · subst j
    rw [ZArrow.delta_self]
    eff
  · rw [ZArrow.delta_of_ne _ h]
    eff

@[effect] lemma id :
    Can (ALL (C : Type*) [Category.{0} C] (A : Cell C) [ERep A.ι]
        [∀ i j, ERep (A.X i ⟶ A.X j)],
      decEqE A.ι ⟶ₑ (INPUT i, getE (𝟙 (A.X i))) ⟶ₑ getE (𝟙 A)) := by
  eff_intro _ _ A _ _ _ _ i j
  eff_change getE (ZArrow.delta A.X i j)
  eff

@[effect] lemma mapTrans :
    Can (ALL (C : Type*) [Category* C] (D : Type*) [Category.{0} D]
        (F G : C ⥤ D) (A : Cell C) [ERep A.ι]
        [∀ i j, ERep (F.obj (A.X i) ⟶ G.obj (A.X j))] (η : F ⟶ G),
      decEqE A.ι ⟶ₑ (INPUT i, getE (η.app (A.X i))) ⟶ₑ
      getE (A.mapTrans η)) := by
  eff_intro _ _ _ _ _ _ A _ _ η _ _
  unfold Cell.mapTrans
  eff_apply diag
  · eff
  · eff_intro (_, h)
    eff_apply h
  · eff_intro i
    eff_change getE (FreeAbelianGroup.of (η.app (A.X i)))
    eff

/-! ## Cells mapped by a functor

The general rule computes `cellData (A.map F)` given the following:
effective scheme data for `F` on the vertices; effective action of `F` on
morphisms between vertices; and effective index, degree and differential
data of `A`. So this covers e.g. both evaluating an index-category cell
by a diagram of schemes and applying base change to a cell of schemes.
-/

lemma cell_map :
    Can (RING R, ALL (C : Type*) [Category.{0} C]
        (F : C ⥤ SchFT R) (A : Cell C) [ERep A.ι]
        [∀ i j, ERep (A.X i ⟶ A.X j)] [∀ i, AGFrame (F.obj (A.X i))],
      (INPUT i, schemeData (F.obj (A.X i))) ⟶ₑ
      (INPUT (i j : A.ι) (a : A.X i ⟶ A.X j), getE (F.map a)) ⟶ₑ
      finData A.ι ⟶ₑ getE A.deg ⟶ₑ getE A.d ⟶ₑ
      cellData (A.map F)) := by
  eff_intro _ _ _ _ _ F A _ _ _ obj _ idx deg _
  eff_split
  · eff_apply idx
  eff_split
  · eff_apply obj
  eff_split
  · eff_apply deg
  · eff_intro i j
    eff_change getE (ZArrow.mapZ F (A.d i j))
    eff

lemma idxCell_map :
    Can (CAT0 J, CAT0 K, EIDXCELL J A, INPUT F : J ⥤ K,
      idxCellData (A.map F)) := by
  eff_intro _ _ _ _ _ _ _ _ A _ _ F
  eff_split
  · eff_change finData A.ι
    eff
  eff_split
  · eff_intro i
    eff_change getE (F.obj (A.X i))
    eff
  eff_split
  · eff_change getE A.deg
    eff
  · eff_intro i j
    eff_change getE (ZArrow.mapZ F (A.d i j))
    eff

attribute [local irreducible] cellData idxCellData
attribute [effect] cell_map idxCell_map

end CellEff

-- Check the intended automation on base change and diagrams.
section

variable [FreeAbAPI]

example :
    Can (ERING R, ECAT J, EIDXCELL J A, EDIAG J R F,
      cellData (A.map F)) := by
  eff

example :
    Can (ERING R, ECAT J, EIDXCELL J A, EDIAG J R F G, INPUT η : F ⟶ G,
      getE (A.mapTrans η)) := by
  eff

example [SchAPI] :
    Can (ERING R S, ECELL R A B, INPUT (u : Sp S ⟶ Sp R) (f : A ⟶ B),
      cellData (A.bch u) ∧ₑ getE (bchMap u f)) := by
  eff

end

end OAI.NumberTheory.Transcendence.Effective
