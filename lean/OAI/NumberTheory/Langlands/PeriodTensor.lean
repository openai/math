module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor `X ⊗[k] A` for `X` an E-module

For an E-linear representation `X` and a period ring `A` over `k` we frequently
form the above tensor. To avoid installing `Module k X`, set
`PT k E X A := (E ⊗[k] A) ⊗[E] X`
instead. This also makes the action of `E ⊗[k] A` particularly easy.
This file has just the definitions and basic lemmas.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable (k E X A : Type) [Field k] [Field E] [Algebra k E]
variable [AddCommGroup X] [Module E X]

section Basic

variable [AddCommGroup A] [Module k A]

/-- The tensor `X ⊗[k] A`, without choosing a `Module k X` instance. -/
abbrev PT := (E ⊗[k] A) ⊗[E] X

-- Shortcut avoids stuck synthesis through two nested `TensorProduct.addCommGroup` instances.
instance (priority := high) : AddCommGroup (PT k E X A) := inferInstance

namespace PT

variable {X A} in
/-- Pure tensor. -/
def tmul : X →ₗ[E] A →ₗ[k] PT k E X A where
  toFun x := {
    toFun a := ((1 : E) ⊗ₜ[k] a) ⊗ₜ[E] x
    map_add' := by intros; simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
    map_smul' := by
      intros; simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RingHom.id_apply]
  }
  map_add' x y := LinearMap.ext fun a => TensorProduct.tmul_add _ _ _
  map_smul' e x := LinearMap.ext fun a => TensorProduct.tmul_smul _ _ _

/-- Compatibility equivalence with native tensor products. -/
def equivTensor [Module k X] [IsScalarTower k E X] :
    PT k E X A ≃ₗ[E] X ⊗[k] A :=
  TensorProduct.comm _ _ _ ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange ..

@[simp] theorem equivTensor_symm_tmul [Module k X] [IsScalarTower k E X] (x : X) (a : A) :
    (equivTensor k E X A).symm (x ⊗ₜ[k] a) = tmul k E x a :=
  rfl

@[simp] theorem equivTensor_tmul [Module k X] [IsScalarTower k E X] (x : X) (a : A) :
    equivTensor k E X A (tmul k E x a) = x ⊗ₜ[k] a :=
  (equivTensor k E X A).apply_symm_apply (x ⊗ₜ[k] a)

variable {k E X A}

/-- Induct on period tensors. -/
@[elab_as_elim] theorem induction_on (x : PT k E X A) {motive : PT k E X A → Prop}
    (zero : motive 0) (tmul : ∀ x a, motive (PT.tmul k E x a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rw [← zero_add x]
  apply add 0 x zero
  induction x using TensorProduct.inductionOn with
  | add _ _ ih ih' => exact add _ _ ih ih'
  | tmul y x =>
    induction y using TensorProduct.inductionOn with
    | add y z ih ih' => rw [TensorProduct.add_tmul]; exact add _ _ ih ih'
    | tmul e a =>
      have : (e ⊗ₜ[k] a) ⊗ₜ[E] x = PT.tmul k E (e • x) a := by
        change _ = ((1 : E) ⊗ₜ[k] a) ⊗ₜ[E] (e • x)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact tmul _ _

variable {Y B : Type} [AddCommGroup Y] [Module E Y] [AddCommGroup B] [Module k B]

/-- Functoriality in X and A. -/
def map (f : X →ₗ[E] Y) (g : A →ₗ[k] B) : PT k E X A →ₗ[E] PT k E Y B :=
  TensorProduct.map (g.baseChange E) f

@[simp] theorem map_tmul (f : X →ₗ[E] Y) (g : A →ₗ[k] B) (x : X) (a : A) :
    map f g (tmul k E x a) = tmul k E (f x) (g a) :=
  rfl

end PT
end Basic

section Algebra

namespace PT

variable [CommRing A] [Algebra k A]

variable {X A} in
@[simp] theorem smul_tmul (e : E) (a : A) (x : X) (b : A) :
    (e ⊗ₜ[k] a) • tmul k E x b = tmul k E (e • x) (a * b) := by
  change _ • (((1 : E) ⊗ₜ[k] b) ⊗ₜ[E] x) =
    ((1 : E) ⊗ₜ[k] (a * b)) ⊗ₜ[E] (e • x)
  rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {A} in
/-- Right multiplication action. -/
def rmul (a : A) : PT k E X A →ₗ[E] PT k E X A :=
  map LinearMap.id (LinearMap.mul k A a)

variable {X A}

@[simp] theorem rmul_tmul (a : A) (x : X) (b : A) :
    rmul k E X a (tmul k E x b) = tmul k E x (a * b) := rfl

theorem one_tmul_smul (a : A) (x : PT k E X A) :
    ((1 : E) ⊗ₜ[k] a) • x = rmul k E X a x := by
  induction x using PT.induction_on with
  | zero => rw [smul_zero, map_zero]
  | add _ _ ih ih' => rw [smul_add, ih, ih', map_add]
  | tmul _ _ => rw [smul_tmul, rmul_tmul, one_smul]

end PT
end Algebra

end OAI.NumberTheory.Langlands
