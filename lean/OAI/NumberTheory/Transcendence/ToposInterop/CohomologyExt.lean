module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-! Form of the Ext correspondence with source placed in degree n. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ToposInterop

open CategoryTheory Abelian DerivedCategory

universe w w'
variable {C : Type*} [Category* C] [Abelian C]
variable [HasDerivedCategory.{w'} C]

variable (C)

abbrev qPure (n : ℤ) : C ⥤ DerivedCategory C :=
  CochainComplex.singleFunctor C n ⋙ Q

def pureShift (n : ℤ) :
    qPure C n ⋙ shiftFunctor _ n ≅ singleFunctor C 0 :=
  Functor.isoWhiskerRight (singleFunctorIsoCompQ C n).symm _ ≪≫
    (singleFunctors C).shiftIso n 0 n (add_zero n)

def targetShift (n : ℤ) :
    qPure C 0 ⋙ shiftFunctor _ n ≅ singleFunctor C 0 ⋙ shiftFunctor _ n :=
  Functor.isoWhiskerRight (singleFunctorIsoCompQ C 0).symm _

variable {C}

def shifted (X Y : C) (n : ℤ) :
    ((qPure C n).obj X ⟶ (qPure C 0).obj Y) ≃+
    ShiftedHom ((singleFunctor C 0).obj X) ((singleFunctor C 0).obj Y) n where
  toEquiv := ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ n)).homEquiv).trans
    (((pureShift C n).app X).homCongr ((targetShift C n).app Y))
  map_add' f g := by
    change _ ≫ (shiftFunctor _ n).map (f+g) ≫ _ = _
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

variable [HasExt.{w} C]

def pureExt (X Y : C) (n : ℕ) :
    ((qPure C n).obj X ⟶ (qPure C 0).obj Y) ≃+ Ext.{w} X Y n :=
  (shifted X Y n).trans Ext.homAddEquiv.symm

variable {X Y X' Y' : C}

lemma pureExt_hom (n : ℕ) (g : (qPure C n).obj X ⟶ (qPure C 0).obj Y) :
    (pureExt X Y n g).hom =
      (pureShift C n).inv.app X ≫ (shiftFunctor _ (n : ℤ)).map g ≫
        (targetShift C n).hom.app Y :=
  Ext.homAddEquiv.apply_symm_apply _

lemma pureExt_pre (n : ℕ) (f : X' ⟶ X) (g : (qPure C n).obj X ⟶ (qPure C 0).obj Y) :
    pureExt X' Y n ((qPure C n).map f ≫ g) =
      (Ext.mk₀ f).comp (pureExt X Y n g) (zero_add _) := by
  apply Ext.ext.{w',w}
  rw [pureExt_hom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, pureExt_hom, Functor.map_comp,
    Category.assoc]
  rw [(pureShift C (n : ℤ)).inv.naturality_assoc]
  rfl

lemma pureExt_post (n : ℕ) (g : (qPure C n).obj X ⟶ (qPure C 0).obj Y) (f : Y ⟶ Y') :
    pureExt X Y' n (g ≫ (qPure C 0).map f) =
      (pureExt X Y n g).comp (Ext.mk₀ f) (add_zero _) := by
  apply Ext.ext.{w',w}
  rw [pureExt_hom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, pureExt_hom, Functor.map_comp]
  simp only [Category.assoc]
  congr 2
  exact (targetShift C n).hom.naturality f

lemma pureExt_zero (f : X ⟶ Y) :
    pureExt X Y 0 ((qPure C 0).map f) = Ext.mk₀ f := by
  apply Ext.ext.{w',w}
  erw [pureExt_hom 0, Ext.mk₀_hom]
  change (pureShift C 0).inv.app X ≫
      (shiftFunctor (DerivedCategory C) (0:ℤ)).map ((qPure C 0).map f) ≫ (targetShift C 0).hom.app Y =
        ShiftedHom.mk₀ (0:ℤ) rfl ((singleFunctor C 0).map f)
  rw [← Functor.comp_map, (targetShift C 0).hom.naturality]
  unfold pureShift targetShift
  rw [SingleFunctors.shiftIso_zero]
  simp [ShiftedHom.mk₀, shiftFunctorZero']
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((shiftFunctorZero (DerivedCategory C) ℤ).inv.naturality ((singleFunctor C 0).map f)).symm

end OAI.NumberTheory.Transcendence.ToposInterop
