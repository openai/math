module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOne
public import OAI.NumberTheory.Langlands.Hyper.Descend
public import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import OAI.NumberTheory.Langlands.Hyper.Extn.BoundaryExact

/-!
# Exactness test for the connecting morphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

variable {R : Type} [Field R] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ ModuleCat.{1} R}

lemma asSys_isSheaf (h : Presheaf.IsSheaf J P) : Hyper.IsSheaf J (asSys P) where
  glue S hs y c := by
    have h' : Presieve.IsSheaf J (P ⋙ forget _) :=
      (isSheaf_iff_isSheaf_of_type ..).mp
        ((Presheaf.isSheaf_iff_isSheaf_comp J P (forget _)).mp h)
    let fam : Presieve.FamilyOfElements (P ⋙ forget _) S.arrows := y
    have hc : fam.Compatible := by
      intro _ _ _ u v f g h₁ h₂ e
      refine (c f h₁ u).trans (Eq.trans ?_ (c g h₂ v).symm)
      congr 1
    exact h' S hs fam hc


lemma SES.lift_coordinate [CharZero R] {A E B D : Cᵒᵖ ⥤ ModuleCat.{1} R}
    (e : SES J A E B) (hD : Presheaf.IsSheaf J D) (q : E ⟶ D)
    (x : Γₘ B) (h : e.boundary x = 0) :
    ∃ d : Γₘ D, ∀ X : C, Loc J fun Y (_ : Y ⟶ X) =>
      ∃ y, appm e.p Y y = x.app Y ∧ appm q Y y = d.app Y := by
  obtain ⟨d,hd⟩ := e.extn.lift_coordinate (asSys_isSheaf hD) (asHom q) (asGlobal x) h
  refine ⟨asGlobal.symm d, fun X => (hd X (ULift.up 1)).mono ?_⟩
  rintro Y u ⟨y,hp,hq⟩
  refine ⟨y, hp.trans ?_, hq.trans ?_⟩
  · rw [asGlobal_app, show (ULift.up.{1} (1 : R)).down = 1 by rfl, one_smul]
    exact x.natural u
  · exact d.natural u _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
