module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Pairings of complexes

`Pairing X Y Z` consists of bi-additive operations indexed by three
degrees, with Leibniz rule. Use `p.f h x y`, `p.leibniz h hi hj hk x y`
where h : i+j=k and hi : i+1 = i', etc.
The induced pairing `p.H h` on cohomology satisfies `p.H_cl`.
Naturality `p.Maps q a b c` and associativity `p.Assoc q r s`
descend to cohomology (`.H` methods).
`p.flip` is the Koszul transpose; graded commutativity means
`p.flip = p`. Also: pre/post-composition, bilinearity over scalars,
DGA laws, pairings of diagrams (`PairingF`).

`Cx.biAdd` makes a bi-additive map `A →+ B →+ C` from bi-additivity.
`Cx.sign : ℤ → ℤ` is (-1)^i; use `sign i • ...`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

/-- (-1)^i. -/
def sign (i : ℤ) : ℤ := i.negOnePow

variable {i j k : ℤ}

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl
lemma sign_add (i j : ℤ) : sign (i+j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_add i j)
lemma sign_sub (i j : ℤ) : sign (i-j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_sub i j)
@[simp] lemma sign_neg (i : ℤ) : sign (-i) = sign i :=
  congrArg Units.val (Int.negOnePow_neg i)
@[simp] lemma sign_add_one (i : ℤ) : sign (i+1) = -sign i :=
  congrArg Units.val (Int.negOnePow_succ i)
@[simp] lemma sign_sub_one (i : ℤ) : sign (i-1) = -sign i := by simp [sign_sub]
lemma sign_natCast (n : ℕ) : sign n = (-1)^n := Int.coe_negOnePow_natCast n
lemma sign_eq_of_even (h : Even (i-j)) : sign i = sign j :=
  congrArg Units.val ((Int.negOnePow_eq_iff i j).mpr h)
@[simp] lemma sign_mul_self (i : ℤ) : sign i * sign i = 1 := by
  rw [← sign_sub, sub_self, sign_zero]

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

@[simp] lemma sign_smul_sign_smul (i : ℤ) (x : A) : sign i • sign i • x = x := by
  rw [← mul_smul, sign_mul_self, one_smul]

@[simp] lemma sign_smul_eq_zero (i : ℤ) (x : A) : sign i • x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← sign_smul_sign_smul i x, h, smul_zero], by rintro rfl; simp⟩

/-- Constructor from bi-additivity. -/
@[implicit_reducible] def biAdd (f : A → B → C)
    (left : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (right : ∀ x y y', f x (y + y') = f x y + f x y') :
    A →+ B →+ C where
  toFun x := {
    toFun := f x
    map_add' := right x
    map_zero' := by simpa using (right x 0 0).symm }
  map_add' x x' := AddMonoidHom.ext (left x x')
  map_zero' := AddMonoidHom.ext fun y => show f 0 y = 0 by
    simpa using (left 0 0 y).symm

@[simp] lemma biAdd_apply (f : A → B → C) (left right) (x y) :
    biAdd f left right x y = f x y := rfl

end

/-- Bi-additive cup operation, with Koszul sign Leibniz rule. -/
structure Pairing (X : Cx.{u}) (Y : Cx.{v}) (Z : Cx.{w}) where
  f {i j k : ℤ} (h : i + j = k) : X.E i →+ Y.E j →+ Z.E k
  leibniz {i j k i' j' k' : ℤ} (h : i + j = k) (hi : i+1 = i') (hj : j+1 = j') (hk : k+1 = k')
    (x : X.E i) (y : Y.E j) :
    Z.d hk (f h x y) =
      f (by omega) (X.d hi x) y + sign i • f (by omega) x (Y.d hj y)

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}

namespace Pairing

@[ext] lemma ext {p q : Pairing X Y Z}
    (h : ∀ i j k (e : i + j = k) x y, p.f e x y = q.f e x y) : p = q := by
  cases p; cases q; congr
  funext i j k e
  exact AddMonoidHom.ext fun x => AddMonoidHom.ext (h _ _ _ e x)

section
variable (p : Pairing X Y Z) (h : i + j = k)

@[simp] lemma cycle {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    Z.Cycle (p.f h x y) := by
  unfold Cycle; rw [p.leibniz h rfl rfl, hx.d_zero, hy.d_zero]; simp

lemma bdry_left {x : X.E i} {y : Y.E j} (hx : X.Bdry x) (hy : Y.Cycle y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨p.f (by omega) x y, ?_⟩
  rw [p.leibniz _ (sub_add_cancel _ _) rfl, hy.d_zero]
  simp

lemma bdry_right {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Bdry y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨y, rfl⟩ := hy
  refine ⟨sign i • p.f (by omega) x y, ?_⟩
  rw [map_zsmul, p.leibniz _ rfl (sub_add_cancel _ _), hx.d_zero]
  simp

-- First descend on the right, for left cycles.
open Classical in
def rightH (p : Pairing X Y Z) (h : i + j = k) (x : X.E i) : Y.H j →+ Z.H k :=
  if hx : X.Cycle x then
    Y.desc (fun y => Z.cl (p.f h x y))
      (by intro y y' hy hy'; simp [hx, hy, hy'])
      (by
        intro y hy
        have b := p.bdry_right h hx hy
        exact (cl_eq_zero b.cycle).mpr b)
  else 0

lemma rightH_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.rightH h x (Y.cl y) = Z.cl (p.f h x y) := by
  rw [rightH, dite_eq_left hx, desc_cl _ _ _ hy]

/-- Induced pairing in cohomology. -/
def H (p : Pairing X Y Z) (h : i + j = k) : X.H i →+ Y.H j →+ Z.H k :=
  X.desc (p.rightH h)
    (by
      intro x x' hx hx'
      apply H_ext
      intro y hy
      simp [rightH_cl, hx, hx', hy])
    (by
      intro x hx
      apply H_ext
      intro y hy
      have b := p.bdry_left h hx hy
      rw [rightH_cl _ _ hx.cycle hy]
      exact (cl_eq_zero b.cycle).mpr b)

@[simp] lemma H_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.H h (X.cl x) (Y.cl y) = Z.cl (p.f h x y) := by
  rw [H, desc_cl _ _ _ hx, rightH_cl _ _ hx hy]

/-- Koszul transpose. -/
def flip (p : Pairing X Y Z) : Pairing Y X Z where
  f {i j _} h := sign (i*j) • (p.f ((add_comm j i).trans h)).flip
  leibniz {i j k i' j' _} h hi hj hk y x := by
    subst i'; subst j'
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.flip_apply, map_zsmul]
    rw [p.leibniz _ rfl rfl, add_mul, one_mul, mul_add, mul_one,
      sign_add, sign_add, smul_add, add_comm]
    simp only [mul_smul]
    rw [smul_comm (sign i), sign_smul_sign_smul]

@[simp] lemma flip_f_apply (y : Y.E i) (x : X.E j) :
    p.flip.f h y x = sign (i*j) • p.f (by omega) x y := rfl

@[simp] lemma flip_flip : p.flip.flip = p := by
  ext i j k h x y
  simp [mul_comm i j]

@[simp] lemma flip_H_apply (y : Y.H i) (x : X.H j) :
    p.flip.H h y x = sign (i*j) • p.H (by omega) x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

/-- Naturality square. -/
def Maps (p : Pairing X Y Z) (q : Pairing X' Y' Z')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z') : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) x y,
    c.f k (p.f h x y) = q.f h (a.f i x) (b.f j y)

section
variable {p} {q : Pairing X' Y' Z'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma Maps.H (m : p.Maps q a b c) (x : X.H i) (y : Y.H j) :
    c.H k (p.H h x y) = q.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [p.H_cl _ hx hy, c.H_cl (p.cycle h hx hy), m, a.H_cl hx, b.H_cl hy,
    q.H_cl _ (hx.map a) (hy.map b)]

lemma Maps.flip (m : p.Maps q a b c) : p.flip.Maps q.flip b a c := by
  intro i j k h y x
  rw [flip_f_apply, flip_f_apply, map_zsmul, m]

lemma Maps.comp {X'' : Cx} {Y'' : Cx} {Z'' : Cx} {r : Pairing X'' Y'' Z''}
    {a' : X' ⟶ₖ X''} {b' : Y' ⟶ₖ Y''} {c' : Z' ⟶ₖ Z''}
    (n : q.Maps r a' b' c') (m : p.Maps q a b c) :
    p.Maps r (a'.comp a) (b'.comp b) (c'.comp c) := by
  intro i j k h x y
  simp only [Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [m, n]

end

def pre (p : Pairing X Y Z) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) : Pairing X' Y' Z where
  f h := biAdd (fun x y => p.f h (a.f _ x) (b.f _ y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [p.leibniz h hi hj, a.comm, b.comm]

@[simp] lemma pre_f_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.E i) (y : Y'.E j) :
    (p.pre a b).f h x y = p.f h (a.f i x) (b.f j y) := rfl

def post (p : Pairing X Y Z) (c : Z ⟶ₖ Z') : Pairing X Y Z' where
  f h := biAdd (fun x y => c.f _ (p.f h x y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [c.comm, p.leibniz h hi hj, map_add, map_zsmul]

@[simp] lemma post_f_apply (c : Z ⟶ₖ Z') (x : X.E i) (y : Y.E j) :
    (p.post c).f h x y = c.f k (p.f h x y) := rfl

@[simp] lemma pre_H_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.H i) (y : Y'.H j) :
    (p.pre a b).H h x y = p.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

@[simp] lemma post_H_apply (c : Z ⟶ₖ Z') (x : X.H i) (y : Y.H j) :
    (p.post c).H h x y = c.H k (p.H h x y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

lemma maps_iff (q : Pairing X' Y' Z') (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z') :
    p.Maps q a b c ↔ p.post c = q.pre a b := by
  constructor
  · intro m; ext i j k h x y; exact m h x y
  · intro m i j k h x y
    exact congrArg (fun r => r.f h x y) m

end

/-- Generalized associativity (arguments ordered left-inner, left-outer,
right-inner, right-outer). -/
def Assoc (p : Pairing X Y Z) (q : Pairing Z X' Z') (r : Pairing Y X' Y')
    (s : Pairing X Y' Z') : Prop :=
  ∀ ⦃i j k ij jk n : ℤ⦄ (h : i+j=ij) (g : j+k=jk) (t : ij+k=n) x y z,
    q.f t (p.f h x y) z = s.f (by omega) x (r.f g y z)

lemma Assoc.H {p : Pairing X Y Z} {q : Pairing Z X' Z'} {r : Pairing Y X' Y'}
    {s : Pairing X Y' Z'} (m : p.Assoc q r s)
    {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (t : ij+k=n)
    (x : X.H i) (y : Y.H j) (z : X'.H k) :
    q.H t (p.H h x y) z = s.H (by omega) x (r.H g y z) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  obtain ⟨z, hz, rfl⟩ := cl_surj z
  rw [p.H_cl h hx hy, r.H_cl g hy hz, q.H_cl _ (p.cycle h hx hy) hz,
    s.H_cl _ hx (r.cycle g hy hz), m h g t]

def LeftLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [X.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h (r • x) y = r • p.f h x y

def RightLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [Y.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h x (r • y) = r • p.f h x y

structure Bilinear (p : Pairing X Y Z) (R : Type*)
    [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  left : p.LeftLinear R
  right : p.RightLinear R

section
variable {R : Type*} [Ring R] [Z.Scalar R] {p : Pairing X Y Z}

lemma LeftLinear.H [X.Scalar R] (hp : p.LeftLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h (r • x) y = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hx, H_cl _ _ (hx.smul r) hy, H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma RightLinear.H [Y.Scalar R] (hp : p.RightLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h x (r • y) = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hy, H_cl _ _ hx (hy.smul r), H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma LeftLinear.flip [X.Scalar R] (hp : p.LeftLinear R) : p.flip.RightLinear R := by
  intro i j k h r x y
  rw [flip_f_apply, flip_f_apply, hp, smul_comm]

lemma RightLinear.flip [Y.Scalar R] (hp : p.RightLinear R) : p.flip.LeftLinear R := by
  intro i j k h r x y
  rw [flip_f_apply, flip_f_apply, hp, smul_comm]

lemma Bilinear.flip [X.Scalar R] [Y.Scalar R] (hp : p.Bilinear R) : p.flip.Bilinear R :=
  ⟨hp.right.flip, hp.left.flip⟩

lemma Bilinear.pre [X.Scalar R] [Y.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    (hp : p.Bilinear R) {a : X' ⟶ₖ X} {b : Y' ⟶ₖ Y} (ha : a.Linear R) (hb : b.Linear R) :
    (p.pre a b).Bilinear R := by
  constructor <;> intro i j k h r x y <;> rw [pre_f_apply, pre_f_apply]
  · rw [ha, hp.left]
  · rw [hb, hp.right]

lemma Bilinear.post [X.Scalar R] [Y.Scalar R] [Z'.Scalar R]
    (hp : p.Bilinear R) {c : Z ⟶ₖ Z'} (hc : c.Linear R) :
    (p.post c).Bilinear R := by
  constructor <;> intro i j k h r x y <;> rw [post_f_apply, post_f_apply]
  · rw [hp.left, hc]
  · rw [hp.right, hc]

end

section
attribute [local instance] scalarInt
lemma bilinear_int (p : Pairing X Y Z) : p.Bilinear ℤ := by
  constructor <;> intro i j k h r x y <;> simp
end

section
variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

def fLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.E i →ₗ[R] Y.E j →ₗ[R] Z.E k :=
  LinearMap.mk₂ R (fun x y => p.f h x y) (by simp) (hp.left h) (by simp) (hp.right h)

def HLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.H i →ₗ[R] Y.H j →ₗ[R] Z.H k :=
  LinearMap.mk₂ R (fun x y => p.H h x y) (by simp) (hp.left.H h) (by simp) (hp.right.H h)

@[simp] lemma fLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.E i) (y : Y.E j) : p.fLinear hp h x y = p.f h x y := rfl

@[simp] lemma HLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.H i) (y : Y.H j) : p.HLinear hp h x y = p.H h x y := rfl

end

/-- DGA axioms (associative and unital). -/
structure DGA (p : Pairing X X X) (e : X.E 0) : Prop where
  assoc : p.Assoc p p p
  cycle_one : X.Cycle e
  one_mul {i : ℤ} (x : X.E i) : p.f (zero_add i) e x = x
  mul_one {i : ℤ} (x : X.E i) : p.f (add_zero i) x e = x

lemma DGA.H_one_mul {p : Pairing X X X} {e : X.E 0} (h : p.DGA e) (x : X.H i) :
    p.H (zero_add i) (X.cl e) x = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [p.H_cl _ h.cycle_one hx, h.one_mul]

lemma DGA.H_mul_one {p : Pairing X X X} {e : X.E 0} (h : p.DGA e) (x : X.H i) :
    p.H (add_zero i) x (X.cl e) = x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [p.H_cl _ hx h.cycle_one, h.mul_one]

end Pairing

variable {C D : Type*} [Category* C] [Category* D]

/-- Natural pairing of diagrams. -/
@[ext] structure PairingF (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) (V : C ⥤ Cx.{w}) where
  app (i : C) : Pairing (P.obj i) (Q.obj i) (V.obj i)
  naturality {i j : C} (f : i ⟶ j) :
    (app i).Maps (app j) (P.map f) (Q.map f) (V.map f)

namespace PairingF

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}
  {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}} {V' : C ⥤ Cx.{w'}}

def flip (p : PairingF P Q V) : PairingF Q P V where
  app i := (p.app i).flip
  naturality f := (p.naturality f).flip

@[simp] lemma flip_app (p : PairingF P Q V) (i : C) : p.flip.app i = (p.app i).flip := rfl
@[simp] lemma flip_flip (p : PairingF P Q V) : p.flip.flip = p := by ext; simp

def pre (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) : PairingF P' Q' V where
  app i := (p.app i).pre (a.app i) (b.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, p.naturality,
      a.naturality_apply, b.naturality_apply]

@[simp] lemma pre_app (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) (i : C) :
    (p.pre a b).app i = (p.app i).pre (a.app i) (b.app i) := rfl

def post (p : PairingF P Q V) (c : NatX V V') : PairingF P Q V' where
  app i := (p.app i).post (c.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, c.naturality_apply, p.naturality]

@[simp] lemma post_app (p : PairingF P Q V) (c : NatX V V') (i : C) :
    (p.post c).app i = (p.app i).post (c.app i) := rfl

def whisker (p : PairingF P Q V) (F : D ⥤ C) : PairingF (F ⋙ P) (F ⋙ Q) (F ⋙ V) where
  app i := p.app (F.obj i)
  naturality f := p.naturality (F.map f)

@[simp] lemma whisker_app (p : PairingF P Q V) (F : D ⥤ C) (i : D) :
    (p.whisker F).app i = p.app (F.obj i) := rfl

def Bilinear (p : PairingF P Q V) (R : Type*) [Ring R]
    [ScalarF R P] [ScalarF R Q] [ScalarF R V] : Prop :=
  ∀ i, (p.app i).Bilinear R

def Maps (p : PairingF P Q V) (q : PairingF P' Q' V')
    (a : NatX P P') (b : NatX Q Q') (c : NatX V V') : Prop :=
  ∀ i, (p.app i).Maps (q.app i) (a.app i) (b.app i) (c.app i)

end PairingF
end OAI.NumberTheory.Transcendence.Cx
