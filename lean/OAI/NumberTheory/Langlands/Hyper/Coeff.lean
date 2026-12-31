module

public import OAI.NumberTheory.Langlands.Hyper.Grade
public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Presheaves and complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

/-- Differential graded vector space structure (total module convention). -/
structure DG (k : Type) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    extends Grade k V where
  d : V →ₗ[k] V
  degree_d : toGrade.Degree toGrade 1 d
  dd : ∀ x, d (d x) = 0

attribute [simp] DG.dd

variable (k : Type) [Field k] (C : Type 1) [SmallCategory C]

/-- A presheaf of vector spaces, with an elementwise API. -/
structure Sys where
  obj : C → Type 1
  [add : ∀ X, AddCommGroup (obj X)]
  [modul : ∀ X, Module k (obj X)]
  res {X Y : C} (f : X ⟶ Y) : obj Y →ₗ[k] obj X
  res_id : ∀ X, res (𝟙 X) = .id
  res_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    res (f ≫ g) x = res f (res g x)

attribute [instance] Sys.add Sys.modul
attribute [simp] Sys.res_id Sys.res_comp

/-- A complex of presheaves. We specify terms via the grading of the total module. -/
structure Coeff extends Sys k C where
  dg : ∀ X, DG k (obj X)
  degree_res {X Y : C} (f : X ⟶ Y) : (dg Y).Degree (dg X).toGrade 0 (res f)
  d_res {X Y : C} (f : X ⟶ Y) (x) : (dg X).d (res f x) = res f ((dg Y).d x)

variable {k C}

abbrev Coeff.gr (V : Coeff k C) (X : C) := (V.dg X).toGrade
/-- Placed in one degree. -/
abbrev Sys.single (P : Sys k C) (i : ℤ) : Coeff k C where
  toSys := P
  dg _ :=
    { Grade.pure k _ i with
      d := 0
      degree_d := Grade.degree_zero
      dd := fun _ => rfl }
  degree_res f := Grade.degree_zero_iff.mpr fun t x =>
    (map_smul (P.res f) ((t : k)^i) x).symm
  d_res f _ := (map_zero (P.res f)).symm

lemma Sys.homog_single (P : Sys k C) (i : ℤ) {X} (x : P.obj X) :
    ((P.single i).dg X).Homog i x := Grade.homog_pure

@[simp] lemma Sys.d_single (P : Sys k C) (i : ℤ) (X) : ((P.single i).dg X).d = 0 := rfl

/-- A degree `m` map on complexes, not necessarily commuting with d. -/
structure IsCochain (V W : Coeff k C) (m : ℤ)
    (f : ∀ X, V.obj X →ₗ[k] W.obj X) : Prop where
  natural {X Y : C} (u : X ⟶ Y) (x) : W.res u (f Y x) = f X (V.res u x)
  degree (X : C) : (V.dg X).Degree (W.dg X).toGrade m (f X)

variable {U V W : Coeff k C} {m n : ℤ}

namespace IsCochain

variable {f g : ∀ X, V.obj X →ₗ[k] W.obj X}

lemma zero : IsCochain V W m 0 where
  natural _ _ := by simp
  degree _ := Grade.degree_zero

lemma add (hf : IsCochain V W m f) (hg : IsCochain V W m g) :
    IsCochain V W m (f + g) where
  natural _ _ := by simp [hf.natural, hg.natural]
  degree _ := (hf.degree _).add (hg.degree _)

lemma smul (hf : IsCochain V W m f) (r : k) : IsCochain V W m (r • f) where
  natural _ _ := by simp [hf.natural]
  degree _ := (hf.degree _).smul _

lemma comp {h : ∀ X, U.obj X →ₗ[k] V.obj X}
    (hf : IsCochain V W m f) (hh : IsCochain U V n h) :
    IsCochain U W (m+n) (fun X => f X ∘ₗ h X) where
  natural _ _ := by simp only [LinearMap.comp_apply, hf.natural, hh.natural]
  degree _ := (hf.degree _).comp (hh.degree _)

end IsCochain

def cycles (V W : Coeff k C) (m : ℤ) : Submodule k (∀ X, V.obj X →ₗ[k] W.obj X) where
  carrier := {f | IsCochain V W m f ∧ ∀ X x, (W.dg X).d (f X x) = f X ((V.dg X).d x)}
  zero_mem' := ⟨.zero, fun _ _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, fun _ _ => by simp [hf', hg']⟩
  smul_mem' := by
    rintro r _ ⟨hf, hf'⟩
    exact ⟨hf.smul r, fun _ _ => by simp [hf']⟩

/-- A degree `m` chain map, in the **signless convention**: commutes with differentials.
Corresponds to the Koszul-signed dg-Hom cycle sending homogeneous `x` to
`(-1)^(m*deg x) • f x`. -/
def Cycle (V W : Coeff k C) (m : ℤ) := ↥(cycles V W m)
deriving AddCommGroup, Module k

namespace Cycle

def app (f : Cycle V W m) (X : C) : V.obj X →ₗ[k] W.obj X := f.1 X

lemma cochain (f : Cycle V W m) : IsCochain V W m f.app := f.2.1

lemma natural (f : Cycle V W m) {X Y : C} (u : X ⟶ Y) (x) :
    W.res u (f.app Y x) = f.app X (V.res u x) := f.cochain.natural ..

lemma degree (f : Cycle V W m) (X : C) : (V.dg X).Degree (W.dg X).toGrade m (f.app X) :=
  f.cochain.degree _

lemma comm (f : Cycle V W m) (X : C) (x) :
    (W.dg X).d (f.app X x) = f.app X ((V.dg X).d x) := f.2.2 ..

@[ext] lemma ext {f g : Cycle V W m} (h : ∀ X x, f.app X x = g.app X x) : f = g :=
  Subtype.ext (funext fun _ => LinearMap.ext (h _))

@[simp] lemma zero_app (X : C) : (0 : Cycle V W m).app X = 0 := rfl

@[simp] lemma add_app (f g : Cycle V W m) (X) : (f + g).app X = f.app X + g.app X := rfl
@[simp] lemma sub_app (f g : Cycle V W m) (X) : (f - g).app X = f.app X - g.app X := rfl
@[simp] lemma neg_app (f : Cycle V W m) (X) : (-f).app X = -f.app X := rfl
@[simp] lemma smul_app (r : k) (f : Cycle V W m) (X) : (r • f).app X = r • f.app X := rfl

def mk (app : ∀ X, V.obj X →ₗ[k] W.obj X)
    (natural : ∀ {X Y : C} (u : X ⟶ Y) (x), W.res u (app Y x) = app X (V.res u x))
    (degree : ∀ X, (V.dg X).Degree (W.dg X).toGrade m (app X))
    (comm : ∀ X x, (W.dg X).d (app X x) = app X ((V.dg X).d x)) :
    Cycle V W m := ⟨app, ⟨natural, degree⟩, comm⟩

def id (V : Coeff k C) : Cycle V V 0 :=
  mk (fun _ => .id) (fun _ _ => rfl) (fun _ => Grade.degree_id) (fun _ _ => rfl)

@[simp] lemma id_app (X) : (id V).app X = .id := rfl

def cast (f : Cycle V W m) (e : m = n) : Cycle V W n :=
  ⟨f.app, e ▸ f.cochain, f.comm⟩

@[simp] lemma cast_app (f : Cycle V W m) (e : m = n) (X) : (f.cast e).app X = f.app X := rfl

def comp (f : Cycle V W m) (g : Cycle U V n) : Cycle U W (m+n) :=
  ⟨_, f.cochain.comp g.cochain, fun _ _ => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩

@[simp] lemma comp_app (f : Cycle V W m) (g : Cycle U V n) (X) :
    (f.comp g).app X = f.app X ∘ₗ g.app X := rfl

def pre (f : Cycle V W m) (g : Cycle U V 0) : Cycle U W m := (f.comp g).cast (add_zero _)

@[simp] lemma pre_app (f : Cycle V W m) (g : Cycle U V 0) (X) :
    (f.pre g).app X = f.app X ∘ₗ g.app X := rfl

def preLinear (g : Cycle U V 0) : Cycle V W m →ₗ[k] Cycle U W m where
  toFun f := f.pre g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma comp_add (f : Cycle V W m) (g h : Cycle U V n) : f.comp (g+h) = f.comp g + f.comp h := by
  ext; simp

lemma comp_smul (f : Cycle V W m) (r : k) (g : Cycle U V n) :
    f.comp (r • g) = r • f.comp g := by
  ext; simp

def postLinear (f : Cycle V W m) : Cycle U V n →ₗ[k] Cycle U W (m+n) where
  toFun := f.comp
  map_add' := f.comp_add
  map_smul' := f.comp_smul

end Cycle

end OAI.NumberTheory.Langlands.Hyper
