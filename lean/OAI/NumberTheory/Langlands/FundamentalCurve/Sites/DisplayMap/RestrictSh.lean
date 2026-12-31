module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Pullback

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k]
variable {D E E' : Display k} [IsSite D]

namespace DisplayMap

variable (F : DisplayMap D E) [IsSiteMap F]

/-- Pullback between the presented topoi. -/
@[implicit_reducible] def restrictSh : E.Sh ⥤ D.Sh :=
  F.restrictSheaf (Type 1)

theorem restrictSh_val (X : E.Sh) :
    (F.restrictSh.obj X).obj = F.functor.op ⋙ X.obj := rfl

theorem restrictSh_map {X Y : E.Sh} (f : X ⟶ Y) :
    (F.restrictSh.map f).hom = Functor.whiskerLeft F.functor.op f.hom := rfl

instance : F.restrictSh.IsRightAdjoint :=
  inferInstanceAs (F.restrictSheaf (Type 1)).IsRightAdjoint

theorem restrictSh_id : (DisplayMap.id D).restrictSh = 𝟭 _ := rfl

/-- Natural isomorphisms of display maps act on restrictions. -/
def restrictShIso {F G : DisplayMap D E} [IsSiteMap F] [IsSiteMap G]
    (e : F.functor ≅ G.functor) : F.restrictSh ≅ G.restrictSh :=
  Functor.sheafPushforwardContinuousIso e (Type 1) _ _

variable [IsSite E]

instance : F.restrictSh.IsLeftAdjoint :=
  F.restrictSheaf_isLeftAdjoint _

theorem restrictSh_comp (G : DisplayMap E E') [IsSiteMap G] :
    (F.comp G).restrictSh = G.restrictSh ⋙ F.restrictSh := rfl

variable {F} {G : DisplayMap E D} [IsSiteMap G]

/-- Adjoint display maps give adjoint pullbacks. -/
def restrictShAdjunction (h : F.functor ⊣ G.functor) :
    F.restrictSh ⊣ G.restrictSh :=
  h.sheafPushforwardContinuous _ _

instance (h : F.functor ⊣ G.functor) [IsIso h.counit] :
    IsIso (restrictShAdjunction h).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf E.J (Type 1)) ?_ _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro Y
  exact inferInstanceAs (IsIso (X.obj.map (h.counit.app Y.unop).op))

end DisplayMap
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
