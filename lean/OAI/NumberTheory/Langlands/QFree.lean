module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Free ℚ-linear category on an ordinary category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open CategoryTheory

universe v v' u u'

@[ext]
structure QFree (C : Type u) where
  of ::
  obj : C

namespace QFree

variable {C : Type u} [Category.{v} C]

instance : Quiver (QFree C) where
  Hom x y := (x.obj ⟶ y.obj) →₀ ℚ

variable {x y z : QFree C}

local instance homGroup : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup ((_ ⟶ _) →₀ ℚ))

local instance homModule : Module ℚ (x ⟶ y) :=
  inferInstanceAs (Module ℚ ((_ ⟶ _) →₀ ℚ))

def gen (f : x.obj ⟶ y.obj) : x ⟶ y := Finsupp.single f 1

@[elab_as_elim]
theorem induction {motive : (x ⟶ y) → Prop} (f : x ⟶ y)
    (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (smul : ∀ (r : ℚ) f, motive f → motive (r • f))
    (gen : ∀ f, motive (gen f)) : motive f := by
  refine Finsupp.induction_linear f zero add fun f r => ?_
  have hr : Finsupp.single f r = r • Finsupp.single f (1 : ℚ) := by simp
  rw [hr]
  exact smul _ _ (gen f)

variable {M : Type*} [AddCommMonoid M] [Module ℚ M]

-- use choice for data irreducible behind characterizations, improving defeq.
theorem exists_desc (m : (x.obj ⟶ y.obj) → M) :
    ∃ t : (x ⟶ y) →ₗ[ℚ] M, ∀ f, t (gen f) = m f := by
  refine ⟨Finsupp.lift _ _ _ m, fun f => ?_⟩
  change Finsupp.lift _ ℚ _ m (Finsupp.single f 1) = _
  simp

def desc (m : (x.obj ⟶ y.obj) → M) : (x ⟶ y) →ₗ[ℚ] M :=
  (exists_desc m).choose

@[simp]
theorem desc_gen (m : (x.obj ⟶ y.obj) → M) (f) : desc m (gen f) = m f :=
  (exists_desc m).choose_spec _

theorem exists_mul (x y z : QFree C) :
    ∃ m : (x ⟶ y) →ₗ[ℚ] (y ⟶ z) →ₗ[ℚ] (x ⟶ z),
      ∀ f g, m (gen f) (gen g) = gen (f ≫ g) := by
  exact ⟨desc (fun f => desc fun g => gen (f ≫ g)), by simp⟩

def mul : (x ⟶ y) →ₗ[ℚ] (y ⟶ z) →ₗ[ℚ] (x ⟶ z) := (exists_mul x y z).choose

theorem by_gen (s t : (x ⟶ y) →ₗ[ℚ] M) (h : ∀ f, s (gen f) = t (gen f)) (f) : s f = t f := by
  induction f using induction with
  | gen f => exact h f
  | _ => simp_all

theorem mul_gen (f : x.obj ⟶ y.obj) (g : y.obj ⟶ z.obj) :
    mul (gen f) (gen g) = gen (f ≫ g) := (exists_mul x y z).choose_spec _ _

instance : Category (QFree C) where
  id x := gen (𝟙 _)
  comp := fun f g => mul f g
  id_comp {x y} f := by
    exact by_gen _ LinearMap.id (by intro; rw [mul_gen, Category.id_comp]; rfl) f
  comp_id {x y} f := by
    change mul.flip (gen (𝟙 _)) f = f
    exact by_gen _ LinearMap.id
      (by intro; rw [LinearMap.flip_apply, mul_gen, Category.comp_id]; rfl) f
  assoc {w x y z} f g h := by
    refine by_gen ((mul.flip h).comp (mul.flip g)) (mul.flip (mul g h)) (fun f => ?_) f
    refine by_gen ((mul.flip h).comp (mul (gen f)))
      ((mul (gen f)).comp (mul.flip h)) (fun g => ?_) g
    refine by_gen (mul (mul (gen f) (gen g))) ((mul (gen f)).comp (mul (gen g))) (fun h => ?_) h
    simp only [mul_gen, LinearMap.comp_apply, Category.assoc]

instance : Preadditive (QFree C) where
  homGroup _ _ := homGroup
  add_comp x _ _ f f' g := by
    simpa only [LinearMap.flip_apply] using! ((mul (x := x)).flip g).map_add f f'
  comp_add _ _ _ f g g' := (mul f).map_add g g'

instance : Linear ℚ (QFree C) where
  homModule _ _ := homModule
  smul_comp x _ _ r f g := by
    simpa only [LinearMap.flip_apply] using! ((mul (x := x)).flip g).map_smul r f
  comp_smul _ _ _ f r g := (mul f).map_smul r g

@[simp] theorem gen_id (x : QFree C) : gen (𝟙 x.obj) = 𝟙 x := rfl

theorem gen_comp (f : x.obj ⟶ y.obj) (g : y.obj ⟶ z.obj) :
    gen (f ≫ g) = gen f ≫ gen g := (mul_gen _ _).symm

def inclusion : C ⥤ QFree C where
  obj := of
  map f := gen f
  map_id _ := rfl
  map_comp _ _ := gen_comp _ _

/-- Coordinates of a morphism. -/
def coeff : (x ⟶ y) ≃ₗ[ℚ] ((x.obj ⟶ y.obj) →₀ ℚ) := LinearEquiv.refl _ _

@[simp] theorem coeff_gen (f : x.obj ⟶ y.obj) :
    coeff (gen f) = Finsupp.single f 1 := rfl

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℚ D] (F : C ⥤ D)

def lift : QFree C ⥤ D where
  obj x := F.obj x.obj
  map := desc F.map
  map_id x := (desc_gen _ _).trans (F.map_id _)
  map_comp {x y z} f g := by
    refine by_gen ((desc F.map).comp (mul.flip g))
      ((Linear.rightComp ℚ _ (desc F.map g)).comp (desc F.map)) (fun f => ?_) f
    refine by_gen ((desc F.map).comp (mul (gen f)))
      ((Linear.leftComp ℚ _ (desc F.map (gen f))).comp (desc F.map)) (fun g => ?_) g
    change desc _ (mul (gen f) (gen g)) = desc _ (gen f) ≫ desc _ (gen g)
    rw [mul_gen, desc_gen, desc_gen, desc_gen, F.map_comp]

instance : (lift F).Additive where
  map_add := (desc F.map).map_add _ _

instance : (lift F).Linear ℚ where
  map_smul _ _ := (desc F.map).map_smul _ _

theorem lift_obj (x : QFree C) : (lift F).obj x = F.obj x.obj := rfl

@[simp]
theorem lift_gen (f : x.obj ⟶ y.obj) : (lift F).map (gen f) = F.map f := desc_gen F.map f

end QFree
end OAI.NumberTheory.Langlands
