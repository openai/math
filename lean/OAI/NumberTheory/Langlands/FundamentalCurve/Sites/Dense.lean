module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D E E' : Display k}

/-- Local equivalence criterion: any target test covered by maps from the image,
maps between images locally from source maps, equality reflected locally. -/
class IsDense (F : DisplayMap D E) : Prop extends IsSiteMap F where
  cover (Y : E.Test) : Locally Y (fun Z f => ∃ (X : D.Test)
      (g : Z ⟶ F.obj X) (h : F.obj X ⟶ Y), g ≫ h = f)
  full {X Y : D.Test} (f : F.obj X ⟶ F.obj Y) :
    Locally X (fun Z g => ∃ h : Z ⟶ Y, F.map h = F.map g ≫ f)
  faithful {X Y : D.Test} (f g : X ⟶ Y) :
    F.map f = F.map g → Locally X (fun _ h => h ≫ f = h ≫ g)


namespace DisplayMap

/-- Read as a comparison over the identity retagging. -/
def view (F : DisplayMap D E) : View (Retag.refl k) D E where
  data := F.data
  map' := F.map
  id' := F.map_id
  comp' := F.map_comp
  base' := F.base_map

instance (F : DisplayMap D E) [IsSiteMap F] : IsSiteView F.view where
  vflat h := h.map F

instance (F : DisplayMap D E) [IsDense F] : IsDenseView F.view where
  cover := IsDense.cover (F := F)
  full := IsDense.full (F := F)
  faithful := IsDense.faithful (F := F)

instance : IsDense (id D) where
  cover _ := Locally.all (fun Z f => ⟨Z, 𝟙 Z, f, Category.id_comp f⟩)
  full f := Locally.all (fun _ g => ⟨g ≫ f, rfl⟩)
  faithful _ _ e := Locally.all (fun _ h => congrArg (h ≫ ·) e)

variable (F : DisplayMap D E) [IsDense F]

theorem hit (Y : E.Test) : Locally Y (fun Z f => ∃ (X : D.Test)
    (g : Z ⟶ F.obj X) (h : F.obj X ⟶ Y), g ≫ h = f) :=
  IsDense.cover (F := F) _

variable [IsSite D] [IsSite E]

instance : F.functor.IsDenseSubsite D.J E.J :=
  inferInstanceAs (F.view.functor.IsDenseSubsite D.J E.J)

theorem restrictSheaf_isEquivalence (A : Type*) [Category* A]
    [Limits.HasLimitsOfSize.{1,1} A] : (F.restrictSheaf A).IsEquivalence := by
  unfold restrictSheaf
  infer_instance

instance [IsSite E'] (G : DisplayMap E E') [IsDense G] : IsDense (F.comp G) where
  cover := IsDenseView.cover (F := F.view.comp G.view)
  full := IsDenseView.full (F := F.view.comp G.view)
  faithful := IsDenseView.faithful (F := F.view.comp G.view)

theorem whiskerLeft_bijective {A : Type*} [Category* A] (P Q : E.Testᵒᵖ ⥤ A)
    (h : Presheaf.IsSheaf E.J Q) :
    Function.Bijective (Functor.whiskerLeft F.functor.op : (P ⟶ Q) → _) :=
  F.view.whiskerLeft_bijective P Q h

theorem sections_bijective (P : E.Testᵒᵖ ⥤ Type*) (h : Presheaf.IsSheaf E.J P) :
    Function.Bijective (F.functor.op.sectionsPrecomp (P := P)) :=
  F.view.sections_bijective P h

end DisplayMap
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
