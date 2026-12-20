module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.CharP.Defs

/-!
# Absolute derivations into a ring

For a ring homomorphism `f : R →+* S`, the absolute derivations along `f` form an `S`-module.
They identify with lifts of `f` to the dual numbers over `S`. In positive characteristic
these maps automatically differentiate relative to any perfect ground field.

* `AbsoluteDerivation f`: absolute derivations along `f`.
* `AbsoluteDerivation.eval`, `AbsoluteDerivation.evals`: evaluate at an element or a family of elements.
* `AbsoluteDerivation.precomp`, `AbsoluteDerivation.postcomp`: compose with ring homomorphisms.
* `AbsoluteDerivation.dual`, `AbsoluteDerivation.ofDual`: the correspondence with maps to `DualNumber S`.
-/

@[expose] public section

namespace OAI.RingTheory

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Absolute derivations along a ring homomorphism `f : R →+* S`. -/
structure AbsoluteDerivation (f : R →+* S) where
  toFun : R → S
  map_add' (x y : R) : toFun (x + y) = toFun x + toFun y
  leibniz' (x y : R) : toFun (x * y) = f x * toFun y + toFun x * f y

namespace AbsoluteDerivation

variable {f : R →+* S}

instance : FunLike (AbsoluteDerivation f) R S where
  coe := AbsoluteDerivation.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : AddMonoidHomClass (AbsoluteDerivation f) R S where
  map_add := AbsoluteDerivation.map_add'
  map_zero D := by
    apply add_left_cancel (a := D 0)
    rw [add_zero]
    simpa only [add_zero] using! (D.map_add' 0 0).symm

@[simp]
theorem mk_apply (d ha hm x) : (AbsoluteDerivation.mk (f := f) d ha hm) x = d x := rfl

@[ext]
theorem ext {D E : AbsoluteDerivation f} (h : ∀ x, D x = E x) : D = E :=
  DFunLike.ext _ _ h

theorem leibniz (D : AbsoluteDerivation f) (x y : R) : D (x * y) = f x * D y + D x * f y :=
  D.leibniz' x y

@[simp]
theorem map_one_eq_zero (D : AbsoluteDerivation f) : D 1 = 0 := by
  apply add_left_cancel (a := D 1)
  simpa only [add_zero, mul_one, map_one, one_mul] using (D.leibniz 1 1).symm

theorem leibniz_pow (D : AbsoluteDerivation f) (x : R) (n : ℕ) :
    D (x ^ n) = n * f x ^ (n - 1) * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', leibniz, ih, map_pow, Nat.cast_succ, Nat.succ_sub_one, add_mul, one_mul, add_mul]
    congr 1
    · rw [← mul_assoc, mul_left_comm (f x), ← pow_succ']
      cases n with
      | zero => simp
      | succ n => rfl
    · exact mul_comm _ _

/-! ## Pointwise module structure -/

section

instance : Zero (AbsoluteDerivation f) where
  zero := ⟨fun _ => 0, fun _ _ => (zero_add _).symm, fun _ _ => by
    rw [zero_mul, mul_zero, zero_add]⟩

instance : Add (AbsoluteDerivation f) where
  add D E := ⟨fun x => D x + E x,
    fun _ _ => by rw [map_add, map_add, add_add_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_add, add_mul, add_add_add_comm]⟩

instance : Neg (AbsoluteDerivation f) where
  neg D := ⟨fun x => -D x,
    fun _ _ => by rw [map_add, neg_add],
    fun _ _ => by rw [leibniz, neg_add, neg_mul, mul_neg]⟩

instance : Sub (AbsoluteDerivation f) where
  sub D E := ⟨fun x => D x - E x,
    fun _ _ => by rw [map_add, map_add, add_sub_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_sub, sub_mul, add_sub_add_comm]⟩

/-- Scalar multiplication by the action of a semiring on the codomain. -/
def scale {A : Type*} [Semiring A] [Module A S] [IsScalarTower A S S] (a : A)
    (D : AbsoluteDerivation f) : AbsoluteDerivation f :=
  ⟨fun x => a • D x, fun _ _ => by rw [map_add, smul_add],
   fun x y => by
     rw [leibniz, smul_add, mul_comm (f x) (D y), ← smul_mul_assoc,
       ← smul_mul_assoc, mul_comm _ (f x)]⟩

instance : AddCommGroup (AbsoluteDerivation f) :=
  letI : SMul ℕ (AbsoluteDerivation f) := ⟨scale⟩
  letI : SMul ℤ (AbsoluteDerivation f) := ⟨scale⟩
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module S (AbsoluteDerivation f) :=
  letI : SMul S (AbsoluteDerivation f) := ⟨scale⟩
  let F : AbsoluteDerivation f →+ (R → S) :=
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ => rfl }
  Function.Injective.module S F (by exact DFunLike.coe_injective) (fun _ _ => rfl)

@[simp] theorem zero_apply (x : R) : (0 : AbsoluteDerivation f) x = 0 := rfl

@[simp] theorem add_apply (D E : AbsoluteDerivation f) (x : R) : (D + E) x = D x + E x := rfl

@[simp] theorem neg_apply (D : AbsoluteDerivation f) (x : R) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D E : AbsoluteDerivation f) (x : R) : (D - E) x = D x - E x := rfl

@[simp] theorem smul_apply (a : S) (D : AbsoluteDerivation f) (x : R) : (a • D) x = a • D x := rfl

end

/-! ## Evaluation and composition -/

variable (f)

/-- Evaluation at a fixed ring element, viewed as a linear functional. -/
def eval (x : R) : AbsoluteDerivation f →ₗ[S] S where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate a derivation at a tuple. -/
def evals {ι : Type*} (x : ι → R) : AbsoluteDerivation f →ₗ[S] (ι → S) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precompose a derivation with a ring homomorphism. -/
def precomp (g : T →+* R) : AbsoluteDerivation f →ₗ[S] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => D (g x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [map_mul, leibniz]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Postcompose a derivation with a ring homomorphism. -/
def postcomp (g : T →+* R) : AbsoluteDerivation g →ₛₗ[f] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => f (D x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [leibniz, map_add, map_mul, map_mul]; rfl⟩
  map_add' D E := ext fun x => map_add f (D x) (E x)
  map_smul' a D := ext fun x => map_mul f a (D x)

variable {f}

/-- Transport derivations along an equality of ring homomorphisms. -/
protected def congr {g : R →+* S} (h : f = g) : AbsoluteDerivation f ≃ₗ[S] AbsoluteDerivation g where
  toFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  invFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (x : R) (D : AbsoluteDerivation f) : eval f x D = D x := rfl

@[simp] theorem evals_apply {ι : Type*} (x : ι → R) (D : AbsoluteDerivation f) (i : ι) :
    evals f x D i = D (x i) := rfl

@[simp] theorem precomp_apply (g : T →+* R) (D : AbsoluteDerivation f) (x : T) :
    precomp f g D x = D (g x) := rfl

@[simp] theorem postcomp_apply (g : T →+* R) (D : AbsoluteDerivation g) (x : T) :
    postcomp f g D x = f (D x) := rfl

@[simp] theorem congr_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation f) (x : R) :
    AbsoluteDerivation.congr h D x = D x := rfl

@[simp] theorem congr_symm_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation g) (x : R) :
    (AbsoluteDerivation.congr h).symm D x = D x := rfl

@[simp] theorem nsmul_apply (n : ℕ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp] theorem zsmul_apply (n : ℤ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (d : ι → AbsoluteDerivation f) (x : R) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x :=
  map_sum (eval f x) d s

/-! ## Constants of a derivation -/

variable (D : AbsoluteDerivation f)

theorem apply_pow_eq_zero_of_cast_eq_zero (p : ℕ) (hp : (p : S) = 0) (x : R) : D (x ^ p) = 0 := by
  rw [leibniz_pow, hp, zero_mul, zero_mul]

theorem apply_pow_charP_eq_zero (p : ℕ) [CharP R p] (x : R) : D (x ^ p) = 0 :=
  D.apply_pow_eq_zero_of_cast_eq_zero p (by rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero]) x

@[simp] theorem map_natCast_eq_zero (n : ℕ) : D n = 0 := by
  rw [← nsmul_one, map_nsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_intCast_eq_zero (n : ℤ) : D n = 0 := by
  rw [← zsmul_one, map_zsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_ofNat_eq_zero (n : ℕ) [n.AtLeastTwo] : D ofNat(n) = 0 :=
  D.map_natCast_eq_zero n

/-- Elements annihilated by a derivation, bundled as a subring. -/
def constants : Subring R where
  carrier := {x | D x = 0}
  add_mem' hx hy := by
    change D (_ + _) = 0
    rw [map_add, show D _ = 0 from hx, show D _ = 0 from hy, add_zero]
  mul_mem' hx hy := by
    change D (_ * _) = 0
    rw [leibniz, show D _ = 0 from hx, show D _ = 0 from hy, zero_mul, mul_zero, add_zero]
  neg_mem' hx := by
    change D (-_) = 0
    rw [map_neg, show D _ = 0 from hx, neg_zero]
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero

@[simp] theorem mem_constants (x : R) : x ∈ D.constants ↔ D x = 0 := Iff.rfl

/-! ## Dual numbers -/

open TrivSqZeroExt

/-- A derivation along `f` considered as a deformation of `f` over the dual numbers. -/
def dual : R →+* DualNumber S where
  toFun x := (f x, D x)
  map_one' := TrivSqZeroExt.ext (map_one f) D.map_one_eq_zero
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (D.leibniz x y)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero D)
  map_add' x y := TrivSqZeroExt.ext (map_add f x y) (map_add D x y)

@[simp] theorem dual_fst (x : R) : (D.dual x).fst = f x := rfl

@[simp] theorem dual_snd (x : R) : (D.dual x).snd = D x := rfl

theorem dual_injective : Function.Injective (dual (f := f)) := by
  intro D E h
  exact AbsoluteDerivation.ext fun x => by rw [← dual_snd D, h, dual_snd]

theorem dual_precomp (g : T →+* R) : (precomp f g D).dual = D.dual.comp g := rfl

/-- Extract the derivation from a deformation of `f` over the dual numbers. -/
def ofDual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) : AbsoluteDerivation f :=
  ⟨fun x => (d x).snd, fun x y => by rw [map_add]; rfl,
    fun x y => by rw [map_mul, DualNumber.snd_mul, h, h]⟩

@[simp] theorem ofDual_apply (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) (x : R) :
    ofDual d h x = (d x).snd := rfl

@[simp] theorem ofDual_dual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) :
    (ofDual d h).dual = d :=
  RingHom.ext fun x => TrivSqZeroExt.ext (h x).symm rfl

end AbsoluteDerivation

end OAI.RingTheory
