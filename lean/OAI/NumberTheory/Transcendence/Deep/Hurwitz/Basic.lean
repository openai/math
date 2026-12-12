module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic

/-!
# Hurwitz polynomials

For a not necessarily commutative coefficient ring, this is the polynomial
algebra with divided-power variable commuting with all coefficients.

We'll use it for constructing path objects; here we give basic constructions,
including compatibility with grading and dg structures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- A finite sum `∑ aᵢ X^[i]`. -/
def Hurwitz (R : Type*) [Ring R] := ℕ →₀ R

namespace Hurwitz

variable {R S : Type*} [Ring R] [Ring S]

instance : AddCommGroup (Hurwitz R) := inferInstanceAs (AddCommGroup (ℕ →₀ R))

/-- As a finitely supported family. -/
def finsupp : Hurwitz R ≃+ (ℕ →₀ R) := AddEquiv.refl _

/-- Coefficient extraction. -/
def cf (n : ℕ) : Hurwitz R →+ R := Finsupp.applyAddHom n

/-- A single term. -/
def term (n : ℕ) : R →+ Hurwitz R := Finsupp.singleAddHom n

@[ext] lemma ext {x y : Hurwitz R} (h : ∀ n, cf n x = cf n y) : x = y :=
  Finsupp.ext h

lemma cf_term (i n : ℕ) (a : R) : cf i (term n a) = if n = i then a else 0 :=
  Finsupp.single_apply

@[simp] lemma cf_term_self (n : ℕ) (a : R) : cf n (term n a) = a := by
  rw [cf_term, ite_eq_left rfl]

lemma cf_term_ne {i n : ℕ} (h : n ≠ i) (a : R) : cf i (term n a) = 0 := by
  rw [cf_term, ite_eq_right h]

lemma sum_term (x : Hurwitz R) :
    ∑ i ∈ (finsupp x).support, term i (cf i x) = x :=
  Finsupp.sum_single (finsupp x)

/-- The subgroup with coefficients in given subgroups. -/
def coeffsIn (C : ℕ → AddSubgroup R) : AddSubgroup (Hurwitz R) where
  carrier := {x | ∀ i, cf i x ∈ C i}
  add_mem' hx hy i := by rw [map_add]; exact add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by rw [map_neg]; exact neg_mem (hx i)

lemma term_mem {C : ℕ → AddSubgroup R} {i : ℕ} {a : R} (h : a ∈ C i) :
    term i a ∈ coeffsIn C := by
  intro j
  rw [cf_term]
  split
  · subst j; exact h
  · exact zero_mem _

@[elab_as_elim]
lemma induction_mem {C : ℕ → AddSubgroup R} {motive : Hurwitz R → Prop}
    {x} (h : x ∈ coeffsIn C)
    (single : ∀ i a, a ∈ C i → motive (term i a))
    (add : ∀ x y, x ∈ coeffsIn C → y ∈ coeffsIn C →
      motive x → motive y → motive (x + y)) : motive x := by
  rw [← sum_term x]
  generalize (finsupp x).support = s
  induction s using Finset.induction_on with
  | empty => simpa using single 0 0 (zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (term_mem (h i)) (sum_mem fun j _ => term_mem (h j))
      (single i _ (h i)) ih

@[elab_as_elim]
lemma induction {motive : Hurwitz R → Prop} (x)
    (single : ∀ i a, motive (term i a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  induction_mem (C := fun _ => ⊤) (motive := motive) (fun _ => trivial)
    (fun i a _ => single i a) (fun x y _ _ => add x y)

def liftAdd {A : Type*} [AddCommMonoid A] (f : ℕ → R →+ A) : Hurwitz R →+ A :=
  Finsupp.liftAddHom f

@[simp] lemma liftAdd_term {A : Type*} [AddCommMonoid A] (f : ℕ → R →+ A) (i a) :
    liftAdd f (term i a) = f i a :=
  Finsupp.liftAddHom_apply_single ..

/-! ## Product -/

def termProduct (i : ℕ) (a : R) : Hurwitz R →+ Hurwitz R :=
  liftAdd fun j => {
    toFun := fun b => term (i+j) ((i+j).choose i • (a * b))
    map_add' := by intros; rw [mul_add, smul_add, map_add]
    map_zero' := by simp }

lemma termProduct_term (i j : ℕ) (a b : R) :
    termProduct i a (term j b) = term (i+j) ((i+j).choose i • (a * b)) :=
  liftAdd_term ..

def product : Hurwitz R →+ Hurwitz R →+ Hurwitz R :=
  liftAdd fun i => {
    toFun := termProduct i
    map_add' := by
      intro a b
      apply AddMonoidHom.ext
      intro x
      induction x using induction with
      | single => simp only [termProduct_term, AddMonoidHom.add_apply, add_mul, smul_add, map_add]
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    map_zero' := by
      apply AddMonoidHom.ext
      intro x
      induction x using induction with
      | single => simp [termProduct_term]
      | add _ _ hx hy => rw [map_add, map_add, hx, hy] }

section

local instance : NonUnitalNonAssocRing (Hurwitz R) where
  mul x y := product x y
  left_distrib x := map_add (product x)
  right_distrib x y z := DFunLike.congr_fun (map_add product x y) z
  mul_zero x := map_zero (product x)
  zero_mul x := DFunLike.congr_fun (map_zero product) x

lemma term_mul_term (i j : ℕ) (a b : R) :
    term i a * term j b = term (i+j) ((i+j).choose i • (a * b)) := by
  change product _ _ = _
  rw [product, liftAdd_term]
  exact termProduct_term ..

instance : Ring (Hurwitz R) where
  mul_assoc x y z := by
    induction x using induction with
    | add _ _ hx hy => rw [add_mul, add_mul, add_mul, hx, hy]
    | single i a =>
    induction y using induction with
    | add _ _ hx hy => rw [mul_add, add_mul, add_mul, mul_add, hx, hy]
    | single j b =>
    induction z using induction with
    | add _ _ hx hy => rw [mul_add, mul_add, mul_add, hx, hy]
    | single k c =>
    simp only [term_mul_term]
    rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← mul_smul, mul_assoc,
      Nat.choose_mul (Nat.le_add_right i j), Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
  one := term 0 1
  one_mul x := by
    change term 0 1 * x = x
    induction x using induction with
    | add _ _ hx hy => rw [mul_add, hx, hy]
    | single => simp [term_mul_term]
  mul_one x := by
    change x * term 0 1 = x
    induction x using induction with
    | add _ _ hx hy => rw [add_mul, hx, hy]
    | single => simp [term_mul_term]

end

lemma coeffsIn_mul {C D E : ℕ → AddSubgroup R} {x y : Hurwitz R}
    (h : ∀ i j a b, a ∈ C i → b ∈ D j → a*b ∈ E (i+j))
    (hx : x ∈ coeffsIn C) (hy : y ∈ coeffsIn D) : x*y ∈ coeffsIn E := by
  refine induction_mem hx ?_ ?_
  · intro i a ha
    refine induction_mem hy ?_ ?_
    · intro j b hb
      rw [term_mul_term]
      exact term_mem (nsmul_mem (h i j a b ha hb) _)
    · rintro _ _ - - h₁ h₂
      rw [mul_add]; exact add_mem h₁ h₂
  · rintro _ _ - - h₁ h₂
    rw [add_mul]; exact add_mem h₁ h₂

def C : R →+* Hurwitz R where
  __ := term 0
  map_one' := rfl
  map_mul' := by intro a b; simp [term_mul_term]

lemma C_eq (a : R) : C a = term 0 a := rfl

lemma C_mul_term (a : R) (i : ℕ) (b : R) : C a * term i b = term i (a*b) := by
  simp [C_eq, term_mul_term]

def aug : Hurwitz R →+* R where
  __ := cf 0
  map_one' := cf_term_self ..
  map_mul' x y := by
    change cf 0 (x*y) = cf 0 x * cf 0 y
    induction x using induction with
    | add _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | single i a =>
    induction y using induction with
    | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | single j b => cases i <;> cases j <;> simp [term_mul_term, cf_term]

lemma aug_eq (x : Hurwitz R) : aug x = cf 0 x := rfl

@[simp] lemma aug_C (a : R) : aug (C a) = a := cf_term_self ..

/-! ## Formal calculus -/

def D : Hurwitz R →+ Hurwitz R :=
  liftAdd fun
    | 0 => 0
    | n+1 => term n

@[simp] lemma D_term_zero (a : R) : D (term 0 a) = 0 := liftAdd_term ..

@[simp] lemma D_C (a : R) : D (C a) = 0 := D_term_zero _

@[simp] lemma D_one : D (1 : Hurwitz R) = 0 := D_C 1

@[simp] lemma D_term_succ (n : ℕ) (a : R) : D (term (n+1) a) = term n a :=
  liftAdd_term ..

@[simp] lemma cf_D (x : Hurwitz R) (i : ℕ) : cf i (D x) = cf (i+1) x := by
  induction x using induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single j => cases j <;> simp [cf_term]

lemma D_mul (x y : Hurwitz R) : D (x*y) = D x * y + x * D y := by
  induction x using induction with
  | add _ _ hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, add_mul, add_mul, add_add_add_comm]
  | single i a =>
  induction y using induction with
  | add _ _ hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add, add_add_add_comm]
  | single j b =>
  cases i <;> cases j
  · simp [term_mul_term]
  · simp [term_mul_term]
  · simp [term_mul_term]
  · rename_i i j
    rw [term_mul_term, Nat.add_succ, D_term_succ, Nat.choose_succ_succ,
      D_term_succ, D_term_succ, term_mul_term, term_mul_term,
      add_smul, map_add, show i+1+j = i+(j+1) by omega]

def prim : Hurwitz R →+ Hurwitz R := liftAdd fun n => term (n+1)

@[simp] lemma prim_term (n : ℕ) (a : R) : prim (term n a) = term (n+1) a :=
  liftAdd_term ..

@[simp] lemma aug_prim (x : Hurwitz R) : aug (prim x) = 0 := by
  induction x using induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single => simp [aug_eq, cf_term]

@[simp] lemma D_prim (x : Hurwitz R) : D (prim x) = x := by
  induction x using induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | single => simp

@[simp] lemma cf_zero_prim (x : Hurwitz R) : cf 0 (prim x) = 0 := aug_prim _

@[simp] lemma cf_succ_prim (x : Hurwitz R) (i : ℕ) :
    cf (i+1) (prim x) = cf i x := by rw [← cf_D, D_prim]

lemma ext_D {x y : Hurwitz R} (h : aug x = aug y) (h' : D x = D y) : x = y :=
  ext fun
  | 0 => h
  | _+1 => by rw [← cf_D, ← cf_D, h']

@[simp] lemma prim_D (x : Hurwitz R) : prim (D x) = x - C (aug x) :=
  ext_D (by simp) (by simp)

/-! ## Coefficient maps -/

def mapAdd (f : R →+ S) : Hurwitz R →+ Hurwitz S :=
  Finsupp.mapRange.addMonoidHom f

@[simp] lemma cf_mapAdd (f : R →+ S) (x : Hurwitz R) (i : ℕ) :
    cf i (mapAdd f x) = f (cf i x) := rfl

@[simp] lemma mapAdd_term (f : R →+ S) (i : ℕ) (a : R) :
    mapAdd f (term i a) = term i (f a) := by
  ext j
  rw [cf_mapAdd, cf_term, cf_term]
  split
  · rfl
  · exact map_zero _

def map (f : R →+* S) : Hurwitz R →+* Hurwitz S where
  __ := mapAdd f.toAddMonoidHom
  map_one' := (mapAdd_term _ 0 1).trans (congrArg (term 0) (map_one f))
  map_mul' x y := by
    change mapAdd _ (x*y) = mapAdd _ x * mapAdd _ y
    induction x using induction with
    | add _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | single =>
    induction y using induction with
    | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | single =>
      rw [term_mul_term, mapAdd_term, mapAdd_term, mapAdd_term, term_mul_term, map_nsmul]
      exact congrArg _ (congrArg _ (map_mul f _ _))

@[simp] lemma cf_map (f : R →+* S) (x : Hurwitz R) (i : ℕ) :
    cf i (map f x) = f (cf i x) := rfl

@[simp] lemma map_term (f : R →+* S) (i : ℕ) (a : R) :
    map f (term i a) = term i (f a) :=
  mapAdd_term ..

/-! ## Grading -/

def degree (A : GA) (i : ℤ) : AddSubgroup (Hurwitz A) := coeffsIn fun _ => A.deg i

private lemma comm_twist {A : GA} {i : ℤ} (f : A →+* A)
    (h : ∀ a b, a ∈ A.deg i → a*b = f b * a)
    {x : Hurwitz A} (hx : x ∈ degree A i) (y) :
    x*y = map f y * x := by
  refine induction_mem hx ?_ ?_
  · intro j a ha
    induction y using induction with
    | single k b =>
      rw [term_mul_term, map_term, term_mul_term, h a b ha, Nat.choose_symm_add, add_comm j]
    | add _ _ h₁ h₂ => rw [mul_add, h₁, h₂, map_add, add_mul]
  · rintro _ _ - - h₁ h₂
    rw [add_mul, h₁, h₂, mul_add]

private lemma sign_odd_aux {A : GA} {i : ℤ} (hi : Odd i)
    {x : Hurwitz A} (hx : x ∈ degree A i) :
    map A.sign x = -x :=
  ext fun j => (A.sign_odd hi (hx j)).trans (map_neg _ _).symm

@[implicit_reducible]
def ga (A : GA) : GA where
  carrier := Hurwitz A
  deg := degree A
  sign := map A.sign
  sign_sign _ := ext fun _ => A.sign_sign _
  one_mem := term_mem A.one_mem
  mul_mem := coeffsIn_mul (fun _ _ _ _ => A.mul_mem)
  sign_even hi hx := ext fun j => A.sign_even hi (hx j)
  sign_odd hi hx := by exact sign_odd_aux hi hx
  comm_even hi hx y := by
    let f := RingHom.id A
    have e : map f y = y := ext fun _ => rfl
    rw [comm_twist f (fun _ _ ha => A.comm_even hi ha _) hx y, e]
  comm_odd hi hx := by exact comm_twist _ (fun _ _ ha => A.comm_odd hi ha _) hx
  mul_self_odd hi hx := by
    refine induction_mem hx ?_ ?_
    · intro j a ha
      rw [term_mul_term, A.mul_self_odd hi ha, smul_zero, map_zero]
    · intro x y hx hy h₁ h₂
      rw [add_mul, mul_add, mul_add, h₁, h₂, zero_add, add_zero,
        comm_twist _ (fun _ _ ha => A.comm_odd hi ha _) hx y,
        sign_odd_aux hi hy, neg_mul, neg_add_cancel]

section
variable {A : GA} {i : ℤ}

lemma mem_deg {x : Hurwitz A} : x ∈ (ga A).deg i ↔ ∀ j, cf j x ∈ A.deg i := Iff.rfl

lemma term_mem_deg (n) {a : A} (h : a ∈ A.deg i) : term n a ∈ (ga A).deg i :=
  term_mem h

lemma D_mem_deg {x : Hurwitz A} (h : x ∈ (ga A).deg i) : D x ∈ (ga A).deg i :=
  fun j => by rw [cf_D]; exact h _

lemma prim_mem_deg {x : Hurwitz A} (h : x ∈ (ga A).deg i) : prim x ∈ (ga A).deg i :=
  fun
  | 0 => by simp
  | _+1 => by rw [cf_succ_prim]; exact h _

@[simp] lemma cf_sign (x : Hurwitz A) (j) :
    cf j ((ga A).sign x) = A.sign (cf j x) := rfl

lemma sign_term (n) (a : A) : (ga A).sign (term n a) = term n (A.sign a) :=
  map_term ..

lemma D_sign (x : Hurwitz A) : D ((ga A).sign x) = (ga A).sign (D x) :=
  ext fun _ => by simp

lemma nonneg (h : A.Nonneg) : (ga A).Nonneg := by
  intro i hi
  refine le_bot_iff.mp fun x hx => ?_
  refine ext fun j => ?_
  rw [map_zero]
  have k := hx j
  rw [h _ hi] at k
  exact k

end

abbrev cdga (A : CDGA) : CDGA where
  toGA := ga A
  d := mapAdd A.d
  d_mem hx j := A.d_mem (hx j)
  d_mul x y := by
    induction x using induction with
    | add _ _ h k =>
      rw [add_mul, map_add, h, k, map_add, map_add, add_mul, add_mul, add_add_add_comm]
    | single =>
    induction y using induction with
    | add _ _ h k =>
      rw [mul_add, map_add, h, k, map_add, mul_add, mul_add, add_add_add_comm]
    | single =>
      rw [term_mul_term, mapAdd_term, mapAdd_term, mapAdd_term, sign_term,
        term_mul_term, term_mul_term, map_nsmul, A.d_mul, smul_add, map_add]
  d_sign _ := ext fun _ => by rw [map_neg]; exact A.d_sign _
  d_d _ := ext fun _ => by rw [map_zero]; exact A.d_d _

variable {A : CDGA}

lemma d_term (n) (a : A) : (cdga A).d (term n a) = term n (A.d a) := mapAdd_term ..

@[simp] lemma cf_d (x : Hurwitz A) (j) : cf j ((cdga A).d x) = A.d (cf j x) := rfl

lemma D_d (x : Hurwitz A) : D ((cdga A).d x) = (cdga A).d (D x) :=
  ext fun _ => by rw [cf_D, cf_d, cf_d, cf_D]

lemma d_prim (x : Hurwitz A) : (cdga A).d (prim x) = prim ((cdga A).d x) :=
  ext fun
  | 0 => by rw [cf_d, cf_zero_prim, cf_zero_prim, map_zero]
  | _+1 => by rw [cf_d, cf_succ_prim, cf_succ_prim, cf_d]

def cHom (A : CDGA) : A.Hom (cdga A) where
  f := C
  map_mem h := term_mem_deg _ h
  map_sign _ := (sign_term ..).symm
  map_d _ := (d_term ..).symm

def augHom (A : CDGA) : (cdga A).Hom A where
  f := aug
  map_mem h := h 0
  map_sign _ := rfl
  map_d _ := rfl

end Hurwitz
end OAI.NumberTheory.Transcendence
