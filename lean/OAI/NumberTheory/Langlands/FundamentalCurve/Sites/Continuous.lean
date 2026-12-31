module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap
public import Mathlib.CategoryTheory.Sites.CoverLifting

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Limits

variable {k k' : Type} [CommRing k] [CommRing k'] {D : Display k} [IsSite D]

theorem continuous_of_basic {E : Display k'} (F : D.Test ⥤ E.Test)
    (covers : ∀ (X : D.Test) (c : BasicCover X), Covering (fun i => F.map (c.f i)))
    (squares : ∀ ⦃P X Y Z : D.Test⦄ {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
      VFlat f → VFlat g → IsPullback p q f g →
        IsPullback (F.map p) (F.map q) (F.map f) (F.map g)) :
    F.IsContinuous D.J E.J where
  op_comp_isSheaf_of_types G := by
    rw [← isSheaf_iff_isSheaf_of_type, isSheaf_iff_basic]
    intro X c x hx
    refine (covers X c).glues G.property x ?_
    apply Matching.of_squares
    intro i j
    obtain ⟨_, _, _, _, sq, _⟩ := (c.vflat j).exists_square (c.f i)
    exact ⟨_, _, _, squares (c.vflat i) (c.vflat j) sq, hx i j _ _ _ sq.w⟩

namespace DisplayMap
variable {E : Display k} (F : DisplayMap D E)

instance [IsSite E] : F.functor.IsCocontinuous D.J E.J :=
  ⟨F.pull_mem⟩

variable [IsSiteMap F]

instance : F.functor.IsContinuous D.J E.J :=
  continuous_of_basic _ (fun _ c => (c.map F).covering)
    (by intros _ _ _ _ _ _ _ _ _ hg h; exact hg.map_square F h)

theorem isSheaf {A : Type*} [Category* A] {G : E.Testᵒᵖ ⥤ A}
    (hG : Presheaf.IsSheaf E.J G) :
    Presheaf.IsSheaf D.J (F.functor.op ⋙ G) :=
  F.functor.op_comp_isSheaf D.J E.J ⟨G, hG⟩

variable (A : Type*) [Category* A]

/-- Restriction of sheaves along a site map. -/
abbrev restrictSheaf : Sheaf E.J A ⥤ Sheaf D.J A :=
  F.functor.sheafPushforwardContinuous A D.J E.J

variable [IsSite E] [HasLimitsOfSize.{1,1} A]

theorem restrictSheaf_isLeftAdjoint : (F.restrictSheaf A).IsLeftAdjoint :=
  (F.functor.sheafAdjunctionCocontinuous A D.J E.J).isLeftAdjoint

variable {A} [HasWeakSheafify D.J A] [HasWeakSheafify E.J A]

noncomputable def sheafifyIso (G : E.Testᵒᵖ ⥤ A) :
    sheafify D.J (F.functor.op ⋙ G) ≅ F.functor.op ⋙ sheafify E.J G :=
  (sheafToPresheaf D.J A).mapIso
    ((F.functor.pushforwardContinuousSheafificationCompatibility A D.J E.J).app G)

@[reassoc] theorem toSheafify_sheafifyIso (G : E.Testᵒᵖ ⥤ A) :
    toSheafify D.J (F.functor.op ⋙ G) ≫ (F.sheafifyIso G).hom =
      Functor.whiskerLeft F.functor.op (toSheafify E.J G) :=
  F.functor.toSheafify_pullbackSheafificationCompatibility A D.J E.J G

end DisplayMap
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
