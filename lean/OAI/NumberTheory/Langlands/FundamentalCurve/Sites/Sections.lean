module

public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Opposite

universe v u w

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)

/-- Presheaf sections. -/
abbrev SAt (X : C) := F.obj (op X)

variable {X Y Z : C}

/-- Restriction. -/
def rsec (f : Y ⟶ X) : SAt F X → SAt F Y := F.map f.op

@[simp] theorem rsec_id (x : SAt F X) : rsec F (𝟙 X) x = x := by
  simp [rsec]

@[simp] theorem rsec_comp (f : Z ⟶ Y) (g : Y ⟶ X) (x : SAt F X) :
    rsec F (f ≫ g) x = rsec F f (rsec F g x) := by
  rw [rsec, op_comp, F.map_comp]
  rfl

@[simp] theorem rsec_inv (f : Y ⟶ X) [IsIso f] (x : SAt F X) :
    rsec F (inv f) (rsec F f x) = x := by rw [← rsec_comp]; simp

@[simp] theorem rsec_inv' (f : Y ⟶ X) [IsIso f] (x : SAt F Y) :
    rsec F f (rsec F (inv f) x) = x := by rw [← rsec_comp]; simp

variable {F} {G H : Cᵒᵖ ⥤ Type w}

/-- Presheaf morphism on sections. -/
def asec (t : F ⟶ G) (X : C) : SAt F X → SAt G X := t.app (op X)

@[simp] theorem asec_id (x : SAt F X) : asec (𝟙 F) X x = x := rfl

@[simp] theorem asec_comp (t : F ⟶ G) (s : G ⟶ H) (x : SAt F X) :
    asec (t ≫ s) X x = asec s X (asec t X x) := rfl

theorem rsec_asec (t : F ⟶ G) (f : Y ⟶ X) (x : SAt F X) :
    rsec G f (asec t X x) = asec t Y (rsec F f x) :=
  ConcreteCategory.congr_hom (t.naturality f.op).symm x

def mkAsec (t : ∀ X, SAt F X → SAt G X)
    (h : ∀ ⦃X Y⦄ (f : Y ⟶ X) (x : SAt F X), rsec G f (t X x) = t Y (rsec F f x)) :
    F ⟶ G where
  app X := ↾(t X.unop)
  naturality _ _ f := by ext x; exact (h f.unop x).symm

@[simp] theorem asec_mkAsec (t : ∀ X, SAt F X → SAt G X) (h) (X : C) :
    asec (mkAsec t h) X = t X := rfl

theorem ext_asec {t s : F ⟶ G} (h : ∀ X x, asec t X x = asec s X x) : t = s := by
  ext X x
  exact h _ _

/-- A global section, evaluated. -/
def gsec (s : F.sections) (X : C) : SAt F X := s.val (op X)

@[simp] theorem rsec_gsec (s : F.sections) (f : Y ⟶ X) :
    rsec F f (gsec s X) = gsec s Y := s.property f.op

def mkGsec (s : ∀ X, SAt F X) (h : ∀ ⦃X Y⦄ (f : Y ⟶ X), rsec F f (s X) = s Y) :
    F.sections :=
  ⟨fun X => s X.unop, fun f => h f.unop⟩

@[simp] theorem gsec_mkGsec (s : ∀ X, SAt F X) (h) :
    gsec (mkGsec s h) = s := rfl

theorem ext_gsec {s t : F.sections} (h : ∀ X, gsec s X = gsec t X) : s = t :=
  Subtype.ext (funext fun X => h X.unop)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
