module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import OAI.NumberTheory.Langlands.Hyper.Signed

/-!
# Differential graded algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

/-- A supercommutative differential graded algebra structure. -/
structure DGA (k : Type) [Field k] (A : Type*) [Ring A] [Algebra k A]
    extends Signed k A, DG k A where
  leibniz (x y : A) : d (x*y) = d x * y + toGrade.par x * d y

variable {k : Type} [Field k] {A B D : Type*}
  [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring D] [Algebra k D]

/-- Morphism of signed algebras. -/
@[ext] structure Signed.Hom (a : Signed k A) (b : Signed k B)
    extends A →ₐ[k] B where
  degree : a.Degree b.toGrade 0 toAlgHom.toLinearMap

namespace Signed.Hom

variable {a : Signed k A} {b : Signed k B} {d : Signed k D}

instance : FunLike (a.Hom b) A B where
  coe f := f.toAlgHom
  coe_injective _ _ h := Hom.ext h

instance : AlgHomClass (a.Hom b) k A B where
  map_mul f := f.map_mul'
  map_add f := f.map_add'
  map_one f := f.map_one'
  map_zero f := f.map_zero'
  commutes f := f.commutes'

@[ext] lemma ext' {f g : a.Hom b} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] lemma toAlgHom_coe (f : a.Hom b) : ⇑f.toAlgHom = f := rfl

lemma scale (f : a.Hom b) (t x) : b.scale t (f x) = f (a.scale t x) := f.degree.eq t x


lemma homog (f : a.Hom b) {i x} (hx : a.Homog i x) : b.Homog i (f x) := f.degree.pres hx

lemma bend (f : a.Hom b) (i x) : b.bend i (f x) = f (a.bend i x) := f.scale ..

def id (a : Signed k A) : a.Hom a where
  toAlgHom := AlgHom.id _ _
  degree := Grade.degree_id

def comp (g : b.Hom d) (f : a.Hom b) : a.Hom d where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  degree := g.degree.comp f.degree

@[simp] lemma id_apply (x) : id a x = x := rfl
@[simp] lemma comp_apply (g : b.Hom d) (f : a.Hom b) (x) : g.comp f x = g (f x) := rfl

end Signed.Hom

namespace DGA

lemma d_one (a : DGA k A) : a.d 1 = 0 := by
  have := a.leibniz 1 1
  rw [a.bend_one,mul_one,one_mul,mul_one] at this
  exact (add_eq_left.mp this.symm)

@[ext] structure Hom (a : DGA k A) (b : DGA k B)
    extends Signed.Hom a.toSigned b.toSigned where
  commute' (x) : b.d (toHom x) = toHom (a.d x)

namespace Hom

variable {a : DGA k A} {b : DGA k B} {d : DGA k D}

instance : FunLike (a.Hom b) A B where
  coe f := f.toHom
  coe_injective _ _ h := Hom.ext h

instance : AlgHomClass (a.Hom b) k A B where
  map_mul f := f.map_mul'
  map_add f := f.map_add'
  map_one f := f.map_one'
  map_zero f := f.map_zero'
  commutes f := f.commutes'

@[ext] lemma ext' {f g : a.Hom b} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h
@[simp] lemma toHom_coe (f : a.Hom b) : ⇑f.toHom = f := rfl
lemma commute (f : a.Hom b) (x) : b.d (f x) = f (a.d x) := f.commute' x
lemma scale (f : a.Hom b) (t x) : b.scale t (f x) = f (a.scale t x) := f.degree.eq t x

lemma homog (f : a.Hom b) {i x} (hx : a.Homog i x) : b.Homog i (f x) := f.degree.pres hx

lemma bend (f : a.Hom b) (i x) : b.bend i (f x) = f (a.bend i x) := f.scale ..

def id (a : DGA k A) : a.Hom a where
  toAlgHom := AlgHom.id _ _
  degree := Grade.degree_id
  commute' _ := rfl

def comp (g : b.Hom d) (f : a.Hom b) : a.Hom d where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  degree := g.degree.comp f.degree
  commute' x := (g.commute (f x)).trans (congrArg g (f.commute x))

@[simp] lemma id_apply (x) : id a x = x := rfl
@[simp] lemma comp_apply (g : b.Hom d) (f : a.Hom b) (x) : g.comp f x = g (f x) := rfl

end Hom
end DGA

/-- Give an algebra the zero differential. -/
abbrev Signed.dga (a : Signed k A) : DGA k A where
  toSigned := a
  d := 0
  degree_d := Grade.degree_zero
  dd _ := rfl
  leibniz _ _ := by simp

open CategoryTheory

/-- A presheaf of differential graded algebras. -/
structure CDGA (k : Type) [Field k] (C : Type 1) [SmallCategory C] where
  obj : C → Type 1
  [ring : ∀ X, Ring (obj X)]
  [alg : ∀ X, Algebra k (obj X)]
  str : ∀ X, DGA k (obj X)
  res {X Y : C} (f : X ⟶ Y) : (str Y).Hom (str X)
  res_id (X : C) (x) : res (𝟙 X) x = x
  res_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    res (f ≫ g) x = res f (res g x)

attribute [instance] CDGA.ring CDGA.alg
attribute [simp] CDGA.res_id CDGA.res_comp

namespace CDGA

variable {C : Type 1} [SmallCategory C]

abbrev coeff (V : CDGA k C) : Coeff k C where
  obj := V.obj
  res f := (V.res f).toLinearMap
  res_id X := LinearMap.ext (V.res_id X)
  res_comp := V.res_comp
  dg X := (V.str X).toDG
  degree_res f := (V.res f).degree
  d_res f := (V.res f).commute

lemma coeff_res (V : CDGA k C) {X Y} (f : X ⟶ Y) (x) :
    V.coeff.res f x = V.res f x := rfl

@[ext] structure Hom (V W : CDGA k C) where
  app : ∀ X, (V.str X).Hom (W.str X)
  natural {X Y} (u : X ⟶ Y) (x) : W.res u (app Y x) = app X (V.res u x)

variable {U V W : CDGA k C}

namespace Hom

def cycle (f : V.Hom W) : Cycle V.coeff W.coeff 0 :=
  Cycle.mk (fun X => (f.app X).toLinearMap) f.natural
    (fun X => (f.app X).degree) (fun X => (f.app X).commute)

lemma cycle_apply (f : V.Hom W) (X x) : f.cycle.app X x = f.app X x := rfl

def id (V : CDGA k C) : V.Hom V where
  app _ := .id _
  natural _ _ := rfl

def comp (g : V.Hom W) (f : U.Hom V) : U.Hom W where
  app X := (g.app X).comp (f.app X)
  natural u x := by rw [DGA.Hom.comp_apply,DGA.Hom.comp_apply,g.natural,f.natural]

@[simp] lemma id_app (X) : (id V).app X = .id _ := rfl

@[simp] lemma comp_app (g : V.Hom W) (f : U.Hom V) (X) :
    (g.comp f).app X = (g.app X).comp (f.app X) := rfl

end Hom
end CDGA
end OAI.NumberTheory.Langlands.Hyper
