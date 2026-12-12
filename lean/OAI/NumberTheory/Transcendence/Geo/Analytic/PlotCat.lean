module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
public import Mathlib.Topology.Category.TopCat.Basic

/-! # Categories of plot spaces

There are two categories here: smooth and holomorphic. The objects are
the same (bundled together with both plot structures).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Analytic

open CategoryTheory

universe u

/-- Plot spaces with morphisms of regularity `k`. -/
structure PlotCat (k : Reg) where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [plots : Plots carrier]

namespace PlotCat
variable {k l : Reg}

attribute [coe] carrier
instance : CoeSort (PlotCat.{u} k) (Type u) := ⟨carrier⟩

attribute [instance] topology plots

@[implicit_reducible] def of (k : Reg) (X : Type u) [TopologicalSpace X] [Plots X] :
    PlotCat.{u} k :=
  ⟨X⟩

@[ext] structure Hom (X Y : PlotCat.{u} k) where
  toFun : X → Y
  regAt' : ∀ x, RegAt k toFun x

instance : Category (PlotCat k) where
  Hom := Hom
  id _ := ⟨id, fun _ => regAt_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ => (g.regAt' _).comp (f.regAt' _)⟩

variable {X Y Z : PlotCat.{u} k}

instance : FunLike (Hom X Y) X Y := ⟨Hom.toFun, fun _ _ => Hom.ext⟩

instance : FunLike (X ⟶ Y) X Y := inferInstanceAs (FunLike (Hom X Y) X Y)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_id (X : PlotCat.{u} k) : (𝟙 X : X → X) = id := rfl

@[simp] theorem coe_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ⇑(f ≫ g) = g ∘ f := rfl

theorem Hom.regAt (f : X ⟶ Y) (x : X) : RegAt k (fun y => f y) x := f.regAt' x

theorem Hom.continuous (f : X ⟶ Y) : Continuous (fun x => f x) :=
  continuous_iff_continuousAt.mpr fun _ => (f.regAt _).continuousAt

def Hom.toContinuousMap (f : X ⟶ Y) : C(X,Y) := ⟨_,f.continuous⟩

@[simp] theorem Hom.coe_toContinuousMap (f : X ⟶ Y) : ⇑f.toContinuousMap = f := rfl

section
variable {A B : Type u} [TopologicalSpace A] [Plots A] [TopologicalSpace B] [Plots B]
  (f : A → B) (hf : ∀ x, RegAt k f x)

def ofHom : of k A ⟶ of k B := ⟨f,hf⟩

@[simp] theorem coe_ofHom : ⇑(ofHom f hf) = f := rfl

end

/-- Underlying space. -/
@[implicit_reducible] def forgetTop (k : Reg) : PlotCat.{u} k ⥤ TopCat where
  obj X := .of X
  map f := TopCat.ofHom f.toContinuousMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem forgetTop_map (f : X ⟶ Y) : ⇑((forgetTop k).map f) = f := rfl

instance : (forgetTop k).Faithful where
  map_injective h := by
    ext x
    exact ConcreteCategory.congr_hom h x

/-- Lower regularity. -/
@[implicit_reducible] def ofLE (le : l ≤ k) : PlotCat.{u} k ⥤ PlotCat.{u} l where
  obj X := of l X
  map f := ofHom f (fun x => (f.regAt x).mono le)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem ofLE_map (le : l ≤ k) (f : X ⟶ Y) : ⇑((ofLE le).map f) = f := rfl

instance (le : l ≤ k) : (ofLE le).Faithful where
  map_injective h := by
    ext x
    exact DFunLike.congr_fun h x

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
