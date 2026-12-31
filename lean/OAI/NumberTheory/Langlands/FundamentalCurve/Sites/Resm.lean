module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Notation for module valued presheaves
-/

@[expose] public section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

universe v u w t

variable {C : Type u} [Category.{v} C] {R : Type t} [Ring R]

/-- Value of a module valued presheaf. -/
abbrev VAt (F : Cᵒᵖ ⥤ ModuleCat.{w} R) (X : C) := F.obj (op X)

variable (F : Cᵒᵖ ⥤ ModuleCat.{w} R) {X Y Z : C}

/-- Restriction for a module valued presheaf. -/
def resm (f : X ⟶ Y) : VAt F Y →ₗ[R] VAt F X :=
  (F.map f.op).hom

@[simp]
theorem resm_id (X : C) :
    resm F (𝟙 X) = LinearMap.id := by unfold resm; rw [op_id, F.map_id]; rfl

@[simp]
theorem resm_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    resm F (f ≫ g) = (resm F f).comp (resm F g) := by
  unfold resm
  rw [op_comp, F.map_comp]
  rfl

theorem resm_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : VAt F Z) :
    resm F (f ≫ g) x = resm F f (resm F g x) := by rw [resm_comp]; rfl

variable {F} {G : Cᵒᵖ ⥤ ModuleCat.{w} R}

/-- Action of a morphism of module valued presheaves. -/
def appm (t : F ⟶ G) (X : C) : VAt F X →ₗ[R] VAt G X := (t.app (op X)).hom

@[simp]
theorem appm_id (F : Cᵒᵖ ⥤ ModuleCat.{w} R) (X : C) :
    appm (𝟙 F) X = LinearMap.id := rfl

@[simp]
theorem appm_comp {H : Cᵒᵖ ⥤ ModuleCat.{w} R}
    (t : F ⟶ G) (s : G ⟶ H) (X : C) :
    appm (t ≫ s) X = (appm s X).comp (appm t X) := rfl

theorem resm_appm (t : F ⟶ G) (f : X ⟶ Y) (x : VAt F Y) :
    resm G f (appm t Y x) = appm t X (resm F f x) := by
  exact congrArg (fun m : VAt F Y ⟶ VAt G X => m.hom x) (t.naturality f.op).symm

/-- Constructor for a morphism of module valued presheaves. -/
def mkAppm (t : ∀ X, VAt F X →ₗ[R] VAt G X)
    (h : ∀ ⦃X Y⦄ (f : X ⟶ Y) (x : VAt F Y), resm G f (t Y x) = t X (resm F f x)) :
    F ⟶ G where
  app X := ModuleCat.ofHom (t X.unop)
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => (h f.unop x).symm

@[simp]
theorem appm_mkAppm (t : ∀ X, VAt F X →ₗ[R] VAt G X)
    (h) (X : C) : appm (mkAppm t h) X = t X := rfl

theorem ext_appm {t s : F ⟶ G}
    (h : ∀ X x, appm t X x = appm s X x) : t = s := by
  ext X x
  exact h _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
