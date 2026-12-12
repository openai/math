module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Category

/-! # Specifications: effective categories

`CatAPI` gives operations on finite categories, and generic search
operations (isomorphisms and natural transformations) for categories of
the size of `SchFT R`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory

/-! ## Prerequisites for generic search -/

/-- How to semitest whether two arrows certify an isomorphism. -/
def inverseTest {C : Type*} [Category* C] (X Y : C) [ERep (X ⟶ Y)] [ERep (Y ⟶ X)] :
    ETask :=
  INPUT (f : X ⟶ Y) (g : Y ⟶ X), semi (f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y)

class CatAPI : Prop where
  -- Finite categories
  fin : Can (INPUT n, finCatData (Fin n))
  finset : Can (ALL (ι : Type) [ERep ι], finData ι ⟶ₑ finCatData (Finset ι))
  unit : Can (finCatData Unit)
  prod : Can (ECAT J K, finCatData (J × K))
  op : Can (ECAT J, finCatData Jᵒᵖ)
  fullSub : Can (ECAT J, INPUT P : ObjectProperty J, finCatData P.FullSubcategory)
  functor : Can (ECAT J K, finCatData (J ⥤ K))

  -- Product projections, pairing of functors
  fst : Can (ECAT J K, getE (CategoryTheory.Prod.fst J K))
  snd : Can (ECAT J K, getE (CategoryTheory.Prod.snd J K))
  sectL : Can (ECAT J K, INPUT k : K, getE (CategoryTheory.Prod.sectL J k))
  sectR : Can (ECAT J K, INPUT j : J, getE (CategoryTheory.Prod.sectR j K))
  swap : Can (ECAT J K, getE (CategoryTheory.Prod.swap J K))
  prod' : Can (ECAT I J K, INPUT (F : I ⥤ J) (G : I ⥤ K), getE (F.prod' G))
  prodF : Can (ECAT I J K L, INPUT (F : I ⥤ K) (G : J ⥤ L), getE (F.prod G))

  -- Isomorphisms from effective operations on morphisms
  isoEq : Can (ALL (C : Type 1) [Category.{0} C] (X Y : C) [ERep (X ⟶ Y)],
    semiEqE (X ⟶ Y) ⟶ₑ semiEqE (X ≅ Y))
  isoEnum : Can (ALL (C : Type 1) [Category.{0} C] (X Y : C)
                      [ERep (X ⟶ Y)] [ERep (Y ⟶ X)],
    enumerate (X ⟶ Y) ⟶ₑ enumerate (Y ⟶ X) ⟶ₑ
    inverseTest X Y ⟶ₑ enumerate (X ≅ Y))
  isIso : Can (ALL (C : Type 1) [Category.{0} C] (X Y : C)
                    [ERep (X ⟶ Y)] [ERep (Y ⟶ X)],
    enumerate (Y ⟶ X) ⟶ₑ inverseTest X Y ⟶ₑ
    INPUT f : X ⟶ Y, semi (IsIso f))
  inv : Can (ALL (C : Type 1) [Category.{0} C] (X Y : C)
                  [ERep (X ⟶ Y)] [ERep (Y ⟶ X)],
    enumerate (Y ⟶ X) ⟶ₑ inverseTest X Y ⟶ₑ
    INPUT f : X ⟶ Y, ALL [IsIso f], getE (CategoryTheory.inv f))

  -- Natural transformations
  natEq : Can (ALL (C : Type 1) [Category.{0} C], ECAT J,
    ALL (F G : J ⥤ C) [∀ i, ERep (F.obj i ⟶ G.obj i)],
      (INPUT i, semiEqE (F.obj i ⟶ G.obj i)) ⟶ₑ semiEqE (F ⟶ G))
  natEnum : Can (ALL (C : Type 1) [Category.{0} C], ECAT J,
    ALL (F G : J ⥤ C) [∀ i, ERep (F.obj i ⟶ G.obj i)],
      (INPUT i, enumerate (F.obj i ⟶ G.obj i)) ⟶ₑ
      (INPUT (i j : J) (f : F.obj i ⟶ G.obj i) (g : F.obj j ⟶ G.obj j) (h : i ⟶ j),
        semi (F.map h ≫ g = f ≫ G.map h)) ⟶ₑ
      enumerate (F ⟶ G))

namespace CatAPI
attribute [effect low] fin finset unit prod op fullSub functor
attribute [effect] fst snd sectL sectR swap prod' prodF isoEq isoEnum isIso inv natEq natEnum
end CatAPI

end OAI.NumberTheory.Transcendence.Effective
