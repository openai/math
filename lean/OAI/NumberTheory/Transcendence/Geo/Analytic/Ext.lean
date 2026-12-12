module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The cotangent exterior algebra for local differential forms

We use the full complex-coefficient exterior algebra on real cotangent space,
so multiplication handles the signs and all degrees at once.

The type is abstracted from its implementation and has an (irrelevant)
submultiplicative choice of norm, allowing us to use the ordinary calculus
on normed vector spaces.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module

/-- Complexified covectors. -/
abbrev Cov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℂ

instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    FiniteDimensional ℂ (Cov E) :=
  .of_restrictScalars_finite ℝ _ _

/-- Exterior algebra of complex-valued forms on a real vector space.
Use `Ext.equiv` to access Mathlib's exterior algebra API directly. -/
def Ext (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [_h : FiniteDimensional ℝ E] :=
  ExteriorAlgebra ℂ (Cov E)

namespace Ext

section
variable (A : Type*) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

private abbrev J := Fin (finrank ℂ A) → ℂ

private def rep : End ℂ A ≃ₐ[ℂ] (J A →L[ℂ] J A) :=
  ((finBasis ℂ A).equivFun.conjAlgEquiv ℂ).trans (End.toContinuousLinearMap (J A))

private abbrev into : A →ₐ[ℂ] (J A →L[ℂ] J A) :=
  (rep A).toAlgHom.comp (Algebra.lmul ℂ A)

private abbrev nr : NormedRing A :=
  NormedRing.induced _ _ (into A) ((rep A).injective.comp Algebra.lmul_injective)

private abbrev na : letI := nr A; NormedAlgebra ℂ A :=
  NormedAlgebra.induced ℂ _ _ (into A)

end

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem fd : FiniteDimensional ℂ (ExteriorAlgebra ℂ (Cov E)) :=
  .of_basis (finBasis ℂ (Cov E)).ExteriorAlgebra

@[no_expose] instance : NormedRing (Ext E) :=
  letI := fd E; nr (ExteriorAlgebra ℂ (Cov E))

@[no_expose] instance : NormedAlgebra ℂ (Ext E) :=
  letI := fd E; na (ExteriorAlgebra ℂ (Cov E))

instance : FiniteDimensional ℂ (Ext E) := fd E
instance : FiniteDimensional ℝ (Ext E) := .trans ℝ ℂ _
instance : CompleteSpace (Ext E) := FiniteDimensional.complete ℂ _

def equiv : Ext E ≃ₐ[ℂ] ExteriorAlgebra ℂ (Cov E) :=
  AlgEquiv.refl

instance : Nontrivial (Ext E) := (equiv E).symm.injective.nontrivial

variable {E}

/-- Degree-one inclusion. -/
def ι : Cov E →ₗ[ℂ] Ext E := ExteriorAlgebra.ι ℂ

@[simp]
theorem equiv_ι (ℓ : Cov E) : equiv E (ι ℓ) = ExteriorAlgebra.ι ℂ ℓ := by rfl

@[simp]
theorem ι_sq (ℓ : Cov E) : ι ℓ * ι ℓ = 0 := ExteriorAlgebra.ι_sq_zero ℓ

theorem ι_comm (ℓ m : Cov E) : ι ℓ * ι m = -(ι m * ι ℓ) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ℓ m)

theorem ι_injective : Function.Injective (ι (E := E)) := ExteriorAlgebra.ι_leftInverse.injective

@[simp] theorem ι_inj (ℓ m : Cov E) : ι ℓ = ι m ↔ ℓ = m := ι_injective.eq_iff

@[simp] theorem ι_eq_zero (ℓ : Cov E) : ι ℓ = 0 ↔ ℓ = 0 := map_eq_zero_iff _ ι_injective

section
variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- Exterior algebra universal property. -/
def lift (f : Cov E →ₗ[ℂ] A) (h : ∀ ℓ, f ℓ * f ℓ = 0) : Ext E →ₐ[ℂ] A :=
  ExteriorAlgebra.lift ℂ ⟨f, h⟩

@[simp]
theorem lift_ι (f : Cov E →ₗ[ℂ] A) (h) (ℓ) : lift f h (ι ℓ) = f ℓ :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

@[ext high] theorem hom_ext {f g : Ext E →ₐ[ℂ] A} (h : ∀ ℓ, f (ι ℓ) = g (ι ℓ)) : f = g :=
  ExteriorAlgebra.hom_ext (LinearMap.ext h)

end

@[elab_as_elim] theorem induction {P : Ext E → Prop}
    (algebraMap : ∀ c, P (algebraMap ℂ (Ext E) c))
    (ι : ∀ ℓ, P (ι ℓ))
    (mul : ∀ x y, P x → P y → P (x * y))
    (add : ∀ x y, P x → P y → P (x + y))
    (x : Ext E) : P x :=
  ExteriorAlgebra.induction algebraMap ι mul add x

@[elab_as_elim] theorem left_induction {P : Ext E → Prop}
    (algebraMap : ∀ c, P (algebraMap ℂ (Ext E) c))
    (add : ∀ x y, P x → P y → P (x + y))
    (ι_mul : ∀ ℓ x, P x → P (ι ℓ * x))
    (x : Ext E) : P x :=
  CliffordAlgebra.left_induction _ algebraMap add (fun x m => ι_mul m x) x

end Ext
end OAI.NumberTheory.Transcendence.Analytic
