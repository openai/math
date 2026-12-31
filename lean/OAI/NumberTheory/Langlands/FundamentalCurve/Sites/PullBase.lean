module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sections
public import Mathlib.CategoryTheory.Limits.Final.Type

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


universe v u w

variable {k : Type} [CommRing k]
variable {D E : Display k}

/-- Pull a presheaf from the affine base to a display. -/
abbrev Display.pullBase (D : Display k) {A : Type u} [Category.{v} A]
    (P : (Aff k)ᵒᵖ ⥤ A) :=
  D.baseFunctor.op ⋙ P

namespace DisplayMap
variable (F : DisplayMap D E)

section
variable {A : Type u} [Category.{v} A] (P : (Aff k)ᵒᵖ ⥤ A)

/-- Compatibility of pull from the base. -/
def pullBaseIso : D.pullBase P ≅ F.functor.op ⋙ E.pullBase P :=
  NatIso.ofComponents (fun _ => .refl _) (fun f => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change P.map (baseMap f.unop).op = P.map (baseMap (F.map f.unop)).op
    rw [F.base_map])

theorem pullBaseIso_hom_app (X) : (F.pullBaseIso P).hom.app X = 𝟙 _ := rfl
theorem pullBaseIso_inv_app (X) : (F.pullBaseIso P).inv.app X = 𝟙 _ := rfl

end

variable (P : (Aff k)ᵒᵖ ⥤ Type w)

/-- Restrict a section from the base. -/
def restrictBase (s : (E.pullBase P).sections) : (D.pullBase P).sections :=
  (Functor.sectionsFunctor _).map (F.pullBaseIso P).inv (F.functor.op.sectionsPrecomp s)

@[simp] theorem gsec_restrictBase (s : (E.pullBase P).sections) (X) :
    gsec (F.restrictBase P s) X = gsec s (F.obj X) := rfl

theorem bijective_restrictBase
    (h : Function.Bijective (F.functor.op.sectionsPrecomp (P := E.pullBase P))) :
    Function.Bijective (F.restrictBase P) :=
  (((Functor.sectionsFunctor _).mapIso (F.pullBaseIso P).symm).toEquiv.bijective).comp h

theorem bijective_restrictBase_of_final [F.functor.Final] :
    Function.Bijective (F.restrictBase P) :=
  F.bijective_restrictBase P (F.functor.op.bijective_sectionsPrecomp _)

end DisplayMap

noncomputable section

/-- Opens. -/
@[implicit_reducible] def opensBase (k : Type) [CommRing k] : (Aff k)ᵒᵖ ⥤ Type where
  obj S := affOpen S.unop
  map f := ↾(preimage f.unop)
  map_id S := by ext U : 3; exact preimage_id U
  map_comp f g := by ext U : 3; exact preimage_comp g.unop f.unop U

/-- Ideals. -/
@[implicit_reducible] def idealsBase (k : Type) [CommRing k] : (Aff k)ᵒᵖ ⥤ Type where
  obj S := Ideal S.unop.unop
  map f := ↾(Ideal.map (coeff f.unop))
  map_id S := by ext I : 3; exact map_coeff_id I
  map_comp f g := by ext I : 3; exact map_coeff_comp g.unop f.unop I

namespace Display.Patch

/-- Identify opens as sections. -/
def sectionsEquiv : D.Patch ≃ (D.pullBase (opensBase k)).sections where
  toFun U := mkGsec U.on (fun _ _ f => U.map f)
  invFun s := ⟨gsec s, fun f => rsec_gsec s f⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gsec_sectionsEquiv (U : D.Patch) (X) : gsec (sectionsEquiv U) X = U.on X := rfl

variable (F : DisplayMap D E)

theorem bijective_restrict
    (h : Function.Bijective (F.restrictBase (opensBase k))) :
    Function.Bijective (fun U : E.Patch => U.restrict F) :=
  sectionsEquiv.symm.bijective.comp (h.comp sectionsEquiv.bijective)

theorem bijective_restrict_of_final [F.functor.Final] :
    Function.Bijective (fun U : E.Patch => U.restrict F) :=
  bijective_restrict F (F.bijective_restrictBase_of_final _)

end Display.Patch

namespace Display.Eqn

/-- Identify ideals as sections. -/
def sectionsEquiv : D.Eqn ≃ (D.pullBase (idealsBase k)).sections where
  toFun U := mkGsec U.on (fun _ _ f => U.map f)
  invFun s := ⟨gsec s, fun f => rsec_gsec s f⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gsec_sectionsEquiv (U : D.Eqn) (X) : gsec (sectionsEquiv U) X = U.on X := rfl

variable (F : DisplayMap D E)

theorem bijective_restrict
    (h : Function.Bijective (F.restrictBase (idealsBase k))) :
    Function.Bijective (fun U : E.Eqn => U.restrict F) :=
  sectionsEquiv.symm.bijective.comp (h.comp sectionsEquiv.bijective)

theorem bijective_restrict_of_final [F.functor.Final] :
    Function.Bijective (fun U : E.Eqn => U.restrict F) :=
  bijective_restrict F (F.bijective_restrictBase_of_final _)

end Display.Eqn

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
