module

public import Mathlib.RingTheory.Derivation.Basic

/-! # Relative tangent vectors for rings

A spelling of `Derivation` with explicit ring maps. Works at arbitrary
ring-valued points. We'll use it in particular on stalks.
-/

@[expose] public section
noncomputable section

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]

/-- The `k`-module of relative tangent vectors for `f` at `x`. -/
def Tangent (f : R →+* A) (x : A →+* k) :=
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  Derivation R A k

namespace Tangent

variable {f : R →+* A} {x : A →+* k}

instance : FunLike (f.Tangent x) A k := by unfold Tangent; infer_instance
instance : AddMonoidHomClass (f.Tangent x) A k := by unfold Tangent; infer_instance
instance : AddCommGroup (f.Tangent x) := by unfold Tangent; infer_instance
instance : Module k (f.Tangent x) := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Module k (Derivation R A k)
  infer_instance

@[ext]
lemma ext {u v : f.Tangent x} (h : ∀ a, u a = v a) : u = v :=
  DFunLike.ext _ _ h

variable (v w : f.Tangent x)

@[simp] lemma zero_apply (a : A) : (0 : f.Tangent x) a = 0 := rfl
@[simp] lemma add_apply (a : A) : (v + w) a = v a + w a := rfl
@[simp] lemma neg_apply (a : A) : (-v) a = -v a := rfl
@[simp] lemma sub_apply (a : A) : (v - w) a = v a - w a := rfl
@[simp] lemma smul_apply (c : k) (a : A) : (c • v) a = c * v a := rfl

@[simp]
lemma base (r : R) : v (f r) = 0 := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.map_algebraMap v r

lemma leibniz (a b : A) : v (a * b) = x a * v b + x b * v a := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.leibniz v a b

@[simp]
lemma one : v 1 = 0 := by simpa using v.base 1

def mk (g : A → k) (add : ∀ a b, g (a + b) = g a + g b)
    (mul : ∀ a b, g (a * b) = x a * g b + x b * g a) (base : ∀ r, g (f r) = 0) :
    f.Tangent x := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Derivation R A k
  exact
    { toFun := g
      map_add' := add
      map_smul' := fun r a ↦ show g (f r * a) = x (f r) * g a by
        rw [mul, base, mul_zero, add_zero]
      leibniz' := mul
      map_one_eq_zero' := show g 1 = 0 by simpa using base 1 }

@[simp]
lemma mk_apply (g add mul base) (a : A) : (mk g add mul base : f.Tangent x) a = g a := rfl

def eval (a : A) : f.Tangent x →ₗ[k] k where
  toFun v := v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma eval_apply (a : A) : eval a v = v a := rfl

variable (f x) in
def evalPi {ι : Type*} (z : ι → A) : f.Tangent x →ₗ[k] (ι → k) where
  toFun v i := v (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalPi_apply {ι : Type*} (z : ι → A) (i : ι) : evalPi f x z v i = v (z i) := rfl

@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (g : ι → f.Tangent x) (a : A) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a :=
  map_sum (eval a) _ _

section

variable [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]

variable (R A k) in
def derivationEquiv :
    (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[k] Derivation R A k where
  toFun v :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, leibniz, base, mul_zero, add_zero]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A k]
      leibniz' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]; exact v.leibniz ..
      map_one_eq_zero' := v.one }
  invFun D := mk D (map_add D)
    (fun a b ↦ by simpa only [Algebra.smul_def] using D.leibniz a b) D.map_algebraMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma derivationEquiv_apply (v) (a : A) : derivationEquiv R A k v a = v a := rfl

@[simp]
lemma derivationEquiv_symm_apply (D) (a : A) : (derivationEquiv R A k).symm D a = D a := rfl

end

variable {ℓ : Type*} [CommRing ℓ]

/-- Map tangent vectors along change of coefficients. -/
def map (e : k →+* ℓ) : f.Tangent x →ₛₗ[e] f.Tangent (e.comp x) where
  toFun v := mk (e ∘ v) (by simp) (by simp [leibniz]) (by simp)
  map_add' u v := ext fun a ↦ map_add e (u a) (v a)
  map_smul' c u := ext fun a ↦ map_mul e c (u a)

@[simp]
lemma map_apply (e : k →+* ℓ) (a : A) : map e v a = e (v a) := rfl

variable {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B} {y : B →+* k}

/-- Functoriality under morphisms. -/
def push (a : S →+* R) (b : B →+* A) (h : b.comp g = f.comp a)
    (he : x.comp b = y) : f.Tangent x →ₗ[k] g.Tangent y where
  toFun v := mk (v ∘ b) (by simp) (by simp [leibniz, ← he]) (fun s ↦ by
    change v (b (g s)) = _
    rw [show b (g s) = f (a s) from RingHom.congr_fun h _, base])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma push_apply (a b) (h) (he) (c : B) :
    push (g := g) (y := y) a b h he v c = v (b c) := rfl

end RingHom.Tangent
