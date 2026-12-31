module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Global sections of presheaves of modules
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite

universe v w
variable {C : Type*} [Category* C] {D : Type*} [Category* D]
variable {R : Type*} [Ring R]

/-- Submodule of compatible families. -/
def globalFamilies (F : Cᵒᵖ ⥤ ModuleCat.{v} R) : Submodule R ((X : C) → F.obj (op X)) where
  carrier := { x | ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f.op (x Y) = x X }
  zero_mem' := by intro _ _ _; simp
  add_mem' := by
    intro _ _ hx hy _ _ f
    simp only [Pi.add_apply, map_add, hx f, hy f]
  smul_mem' := by
    intro _ _ hx _ _ f
    simp only [Pi.smul_apply, map_smul, hx f]

/-- Global sections. -/
def Γₘ (F : Cᵒᵖ ⥤ ModuleCat.{v} R) := ↥(globalFamilies F)

namespace Γₘ

variable {F G H : Cᵒᵖ ⥤ ModuleCat.{v} R}

instance : AddCommGroup (Γₘ F) := inferInstanceAs <| AddCommGroup (globalFamilies F)

instance : Module R (Γₘ F) :=
  inferInstanceAs <| Module R (globalFamilies F)

/-- Value at an object. -/
def app (x : Γₘ F) (X : C) : F.obj (op X) := x.1 X

theorem natural (x : Γₘ F) {X Y : C} (f : X ⟶ Y) :
    F.map f.op (x.app Y) = x.app X := x.2 f

@[ext] theorem ext {x y : Γₘ F} (h : ∀ X, x.app X = y.app X) : x = y :=
  Subtype.ext <| funext h

/-- Constructor. -/
def mk (a : (X : C) → F.obj (op X))
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map f.op (a Y) = a X) : Γₘ F := ⟨a, @h⟩

@[simp] theorem mk_app (a : (X : C) → F.obj (op X)) (h) (X : C) :
    (mk a h).app X = a X := rfl

@[simp] theorem zero_app (X : C) : (0 : Γₘ F).app X = 0 := rfl

@[simp] theorem add_app (x y : Γₘ F) (X) : (x + y).app X = x.app X + y.app X := rfl

@[simp] theorem neg_app (x : Γₘ F) (X) : (-x).app X = -x.app X := rfl

@[simp] theorem sub_app (x y : Γₘ F) (X) : (x - y).app X = x.app X - y.app X := rfl

@[simp] theorem smul_app (r : R) (x : Γₘ F) (X) : (r • x).app X = r • x.app X := rfl

/-- Evaluation. -/
def eval (X : C) : Γₘ F →ₗ[R] (F.obj (op X)) where
  toFun x := x.app X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (x : Γₘ F) (X) : eval X x = x.app X := rfl


/-- Push global sections along a morphism of presheaves. -/
def map (η : F ⟶ G) : Γₘ F →ₗ[R] Γₘ G where
  toFun x := mk (fun X => η.app (op X) (x.app X)) fun {X Y} f => by
    have h := ConcreteCategory.congr_hom (η.naturality f.op).symm (x.app Y)
    simpa only [ConcreteCategory.comp_apply, x.natural] using h
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem map_app (η : F ⟶ G) (x : Γₘ F) (X) :
    (map η x).app X = η.app (op X) (x.app X) := rfl

@[simp] theorem map_id (x : Γₘ F) : map (𝟙 F) x = x := rfl

theorem map_comp (η : F ⟶ G) (θ : G ⟶ H) (x : Γₘ F) :
    map (η ≫ θ) x = map θ (map η x) := rfl

/-- Global sections respect isomorphism. -/
def mapIso (i : F ≅ G) : Γₘ F ≃ₗ[R] Γₘ G where
  __ := map i.hom
  invFun := map i.inv
  left_inv x := by
    change map _ (map _ x) = _
    rw [← map_comp, i.hom_inv_id, map_id]
  right_inv x := by
    change map _ (map _ x) = _
    rw [← map_comp, i.inv_hom_id, map_id]

/-- Restrict to another category. -/
def res (i : D ⥤ C) : Γₘ F →ₗ[R] Γₘ (i.op ⋙ F) where
  toFun x := mk (fun X => x.app (i.obj X)) fun f => x.natural (i.map f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


@[simp] theorem res_app (i : D ⥤ C) (x : Γₘ F) (X) :
    (res i x).app X = x.app (i.obj X) := rfl

/-- Universal property: maps into global sections correspond to morphisms from constants. -/
def coneEquiv (M : ModuleCat.{v} R) :
    (M →ₗ[R] Γₘ F) ≃ ((Functor.const Cᵒᵖ).obj M ⟶ F) where
  toFun t :=
    { app := fun X => ModuleCat.ofHom ((eval X.unop).comp t)
      naturality := fun X Y f => by
        ext x
        exact ((t x).natural f.unop).symm }
  invFun η :=
    { toFun := fun m => mk (fun X => η.app (op X) m)
        (fun f => (ConcreteCategory.congr_hom (η.naturality f.op) m).symm)
      map_add' := fun x y => ext fun X => (η.app (op X)).hom.map_add x y
      map_smul' := fun r x => ext fun X => (η.app (op X)).hom.map_smul r x }
  left_inv _ := rfl
  right_inv _ := rfl

end Γₘ

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
