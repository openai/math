module

public import OAI.NumberTheory.Langlands.Hyper.Internal
import Mathlib.Tactic.Module
import OAI.NumberTheory.Langlands.Hyper.Grade.Limited

/-!
# Local complex through grade two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open CategoryTheory Hyper

/-- A form product and a projection. -/
structure Flash (k : Type) [Field k] where
  V : Type 1
  M : Type 1
  W : Type 1
  [addV : AddCommGroup V]
  [addM : AddCommGroup M]
  [addW : AddCommGroup W]
  [modV : Module k V]
  [modM : Module k M]
  [modW : Module k W]
  p : M →ₗ[k] W
  μ : V →ₗ[k] V →ₗ[k] W
  skew (x y) : μ x y = -μ y x

namespace Flash
attribute [instance] addV addM addW modV modM modW

variable {k : Type} [Field k] (F : Flash k)

def R := k × F.V × F.M × F.W
deriving AddCommGroup, Module k

open LinearMap

def a : F.R →ₗ[k] k := fst ..
def b : F.R →ₗ[k] F.V := fst .. ∘ₗ snd ..
def c : F.R →ₗ[k] F.M := fst .. ∘ₗ snd .. ∘ₗ snd ..
def d : F.R →ₗ[k] F.W := snd .. ∘ₗ snd .. ∘ₗ snd ..

def pack {U : Type*} [AddCommGroup U] [Module k U]
    (f : U →ₗ[k] k) (g : U →ₗ[k] F.V) (h : U →ₗ[k] F.M) (s : U →ₗ[k] F.W) :
    U →ₗ[k] F.R := f.prod (g.prod (h.prod s))

def form := F.pack 0 id 0 0
def slip := F.pack 0 0 id 0
def last := F.pack 0 0 0 id

lemma ext {x y : F.R} (ha : F.a x = F.a y) (hb : F.b x = F.b y)
    (hc : F.c x = F.c y) (hd : F.d x = F.d y) : x = y :=
  Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

instance : One F.R := ⟨(1,0,0,0)⟩
instance : Mul F.R :=
  ⟨fun x y => (F.a x * F.a y,
    F.a x • F.b y + F.a y • F.b x,
    F.a x • F.c y + F.a y • F.c x,
    F.a x • F.d y + F.a y • F.d x + F.μ (F.b x) (F.b y))⟩

@[simp] lemma a_one : F.a 1 = 1 := rfl
@[simp] lemma b_one : F.b 1 = 0 := rfl
@[simp] lemma c_one : F.c 1 = 0 := rfl
@[simp] lemma d_one : F.d 1 = 0 := rfl
@[simp] lemma a_form (x) : F.a (F.form x) = 0 := rfl
@[simp] lemma b_form (x) : F.b (F.form x) = x := rfl
@[simp] lemma c_form (x) : F.c (F.form x) = 0 := rfl
@[simp] lemma d_form (x) : F.d (F.form x) = 0 := rfl
@[simp] lemma a_slip (x) : F.a (F.slip x) = 0 := rfl
@[simp] lemma b_slip (x) : F.b (F.slip x) = 0 := rfl
@[simp] lemma c_slip (x) : F.c (F.slip x) = x := rfl
@[simp] lemma d_slip (x) : F.d (F.slip x) = 0 := rfl
@[simp] lemma a_last (x) : F.a (F.last x) = 0 := rfl
@[simp] lemma b_last (x) : F.b (F.last x) = 0 := rfl
@[simp] lemma c_last (x) : F.c (F.last x) = 0 := rfl
@[simp] lemma d_last (x) : F.d (F.last x) = x := rfl

@[simp] lemma a_mul (x y) : F.a (x*y) = F.a x * F.a y := rfl
@[simp] lemma b_mul (x y) : F.b (x*y) = F.a x • F.b y + F.a y • F.b x := rfl
@[simp] lemma c_mul (x y) : F.c (x*y) = F.a x • F.c y + F.a y • F.c x := rfl
@[simp] lemma d_mul (x y) : F.d (x*y) =
    F.a x • F.d y + F.a y • F.d x + F.μ (F.b x) (F.b y) := rfl

lemma assoc (x y z : F.R) : x * y * z = x * (y * z) := by
  apply F.ext <;> simp [mul_assoc] <;> module

instance : Ring F.R where
  mul_assoc := F.assoc
  one_mul _ := by apply F.ext <;> simp
  mul_one _ := by apply F.ext <;> simp
  zero_mul _ := by apply F.ext <;> simp
  mul_zero _ := by apply F.ext <;> simp
  left_distrib _ _ _ := by apply F.ext <;> simp [mul_add,add_smul] <;> abel
  right_distrib _ _ _ := by apply F.ext <;> simp [add_mul,add_smul] <;> abel
  __ := (inferInstance : AddCommGroup F.R)

instance : Algebra k F.R := Algebra.ofModule
  (by intros; apply F.ext <;> simp [mul_assoc] <;> module)
  (by intros; apply F.ext <;> simp [mul_left_comm] <;> module)

/-- Cochain grading for j=1, internal grading for j=2. -/
def gr (j : ℤ) : Grade k F.R :=
  .prod (.pure _ _ 0) (.prod (.pure _ _ 1) (.prod (.pure _ _ j) (.pure _ _ 2)))

@[simp] lemma a_scale (j t x) :
    F.a ((F.gr j).scale t x) = (t:k)^(0:ℤ) • F.a x := rfl
@[simp] lemma b_scale (j t x) :
    F.b ((F.gr j).scale t x) = (t:k)^(1:ℤ) • F.b x := rfl
@[simp] lemma c_scale (j t x) :
    F.c ((F.gr j).scale t x) = (t:k)^(j:ℤ) • F.c x := rfl
@[simp] lemma d_scale (j t x) :
    F.d ((F.gr j).scale t x) = (t:k)^(2:ℤ) • F.d x := rfl

lemma homog_one (j) : (F.gr j).Homog 0 1 :=
  fun _ => by apply F.ext <;> simp

lemma homog_form (j x) : (F.gr j).Homog 1 (F.form x) :=
  fun _ => by apply F.ext <;> simp
lemma homog_slip (j x) : (F.gr j).Homog j (F.slip x) :=
  fun _ => by apply F.ext <;> simp
lemma homog_last (j x) : (F.gr j).Homog 2 (F.last x) :=
  fun _ => by apply F.ext <;> simp

lemma mult (j t x y) :
    (F.gr j).scale t (x*y) = (F.gr j).scale t x * (F.gr j).scale t y := by
  apply F.ext <;> simp [zpow_ofNat] <;> module

lemma spin (j l t) : (F.gr j).Degree (F.gr j) 0 ((F.gr l).scale t) :=
  Grade.degree_zero_iff.mpr fun _ _ => by
    apply F.ext <;> simp <;> exact smul_comm ..

variable [CharZero k] {i j : ℤ} {x : F.R}

lemma a_kill (hx : (F.gr j).Homog i x) : i ≠ 0 → F.a x = 0 :=
  Grade.Single.kill (F.a_scale j) hx
lemma b_kill (hx : (F.gr j).Homog i x) : i ≠ 1 → F.b x = 0 :=
  Grade.Single.kill (F.b_scale j) hx
lemma c_kill (hx : (F.gr j).Homog i x) : i ≠ j → F.c x = 0 :=
  Grade.Single.kill (F.c_scale j) hx
lemma d_kill (hx : (F.gr j).Homog i x) : i ≠ 2 → F.d x = 0 :=
  Grade.Single.kill (F.d_scale j) hx

lemma comm (hx : (F.gr 1).Homog i x) (y) :
    x*y = (F.gr 1).bend i y * x := by
  by_cases h : i = 0
  · subst i
    apply F.ext <;> simp [F.b_kill hx (by decide),mul_comm,add_comm]
  by_cases g : i = 1
  · subst i
    apply F.ext <;> simp [Grade.bend,F.a_kill hx h]
    rw [F.skew]
  · apply F.ext <;> simp [Grade.bend,F.a_kill hx h,F.b_kill hx g]

def diff : F.R →ₗ[k] F.R := -(F.last ∘ₗ F.p ∘ₗ F.c)

omit [CharZero k] in
lemma diff_eq (x) : F.diff x = -F.last (F.p (F.c x)) := rfl

omit [CharZero k] in
lemma degree_diff : (F.gr 2).Degree (F.gr 2) 0 F.diff :=
  Grade.degree_zero_iff.mpr fun _ _ => by apply F.ext <;> simp [F.diff_eq]

omit [CharZero k] in
lemma mul_last (x y) : x * F.last y = F.last (F.a x • y) := by
  apply F.ext <;> simp

omit [CharZero k] in
lemma last_mul (x y) : F.last x * y = F.last (F.a y • x) := by
  apply F.ext <;> simp

def dga : DGA k F.R where
  toGrade := F.gr 1
  homog_one := F.homog_one 1
  mult := F.mult 1
  comm := F.comm
  d := F.diff
  dd _ := by simp [F.diff_eq]
  degree_d := fun _ _ => by
    apply F.ext <;> simp [F.diff_eq,zpow_ofNat,pow_two]
    exact mul_smul ..
  leibniz _ _ := by
    simp [F.diff_eq,mul_last,last_mul,Grade.par,Grade.bend]

lemma vanish (hx : (F.gr 2).Homog i x) (hy : (F.gr 1).Homog j x)
    (h : i < j ∨ i = 2 ∧ j < 1) : x = 0 := by
  apply F.ext <;> rw [map_zero]
  · by_cases e : i = 0
    · exact F.a_kill hy (by omega)
    · exact F.a_kill hx e
  · by_cases e : i = 1
    · exact F.b_kill hy (by omega)
    · exact F.b_kill hx e
  · by_cases e : i = 2
    · exact F.c_kill hy (by omega)
    · exact F.c_kill hx e
  · by_cases e : i = 2
    · exact F.d_kill hy (by omega)
    · exact F.d_kill hx e

lemma high (hx : (F.gr 2).Homog i x) (hi : 2 < i) : x = 0 := by
  apply F.ext <;> rw [map_zero]
  · exact F.a_kill hx (by omega)
  · exact F.b_kill hx (by omega)
  · exact F.c_kill hx (by omega)
  · exact F.d_kill hx (by omega)

lemma two_one (hx : (F.gr 2).Homog 2 x) (hy : (F.gr 1).Homog 1 x) :
    F.slip (F.c x) = x := by
  apply F.ext <;>
    simp [F.a_kill hx (by decide), F.b_kill hx (by decide), F.d_kill hy (by decide)]

variable {G : Flash k}

structure Hom (F G : Flash k) where
  v : F.V →ₗ[k] G.V
  m : F.M →ₗ[k] G.M
  w : F.W →ₗ[k] G.W
  comm (x : F.M) : G.p (m x) = w (F.p x)
  mul (x y : F.V) : G.μ (v x) (v y) = w (F.μ x y)

namespace Hom

variable {F} (f : F.Hom G)

def lin : F.R →ₗ[k] G.R :=
  G.pack F.a (f.v.comp F.b) (f.m.comp F.c) (f.w.comp F.d)

omit [CharZero k] in
@[local simp] lemma a_lin (x) : G.a (f.lin x) = F.a x := rfl
omit [CharZero k] in
@[local simp] lemma b_lin (x) : G.b (f.lin x) = f.v (F.b x) := rfl
omit [CharZero k] in
@[local simp] lemma c_lin (x) : G.c (f.lin x) = f.m (F.c x) := rfl
omit [CharZero k] in
@[local simp] lemma d_lin (x) : G.d (f.lin x) = f.w (F.d x) := rfl

omit [CharZero k] in
lemma degree (i) : (F.gr i).Degree (G.gr i) 0 f.lin :=
  Grade.degree_zero_iff.mpr fun _ _ => by apply G.ext <;> simp

def map : F.dga.Hom G.dga where
  toAlgHom := AlgHom.ofLinearMap f.lin (by apply G.ext <;> simp)
    (fun _ _ => by apply G.ext <;> simp [f.mul])
  degree := f.degree 1
  commute' x := by
    change G.diff (f.lin x) = f.lin (F.diff x)
    apply G.ext <;> simp [diff_eq,f.comm]

@[simp] lemma a_map (x) : G.a (f.map x) = F.a x := rfl
@[simp] lemma b_map (x) : G.b (f.map x) = f.v (F.b x) := rfl
@[simp] lemma c_map (x) : G.c (f.map x) = f.m (F.c x) := rfl
@[simp] lemma d_map (x) : G.d (f.map x) = f.w (F.d x) := rfl

end Hom
end Flash
end OAI.NumberTheory.Langlands.HeckeLFunctions
