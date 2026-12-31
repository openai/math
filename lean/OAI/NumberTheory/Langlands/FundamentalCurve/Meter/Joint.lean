module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Joint actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

variable {k : Type} [Field k]

section
variable (R S : CommAlgCat.{0} k)

abbrev pairRing := CommAlgCat.of k (R ⊗[k] S)

abbrev left : R ⟶ pairRing R S := CommAlgCat.ofHom includeLeft
abbrev right : S ⟶ pairRing R S := CommAlgCat.ofHom includeRight

end

variable {R S T : CommAlgCat.{0} k}

section
variable {L : Type} [Ring L] [Algebra k L]

def joint (ρ : R →ₐ[k] L) (σ : S →ₐ[k] L) (h : ∀ x y, Commute (ρ x) (σ y)) :
    pairRing R S →ₐ[k] L :=
  lift ρ σ h

lemma joint_left (ρ : R →ₐ[k] L) (σ : S →ₐ[k] L) (h) (x) :
    joint ρ σ h (left R S x) = ρ x :=
  DFunLike.congr_fun (lift_comp_includeLeft ρ σ h) x

lemma joint_right (ρ : R →ₐ[k] L) (σ : S →ₐ[k] L) (h) (y) :
    joint ρ σ h (right R S y) = σ y :=
  DFunLike.congr_fun (lift_comp_includeRight ρ σ h) y

lemma joint_ext {f g : pairRing R S →ₐ[k] L}
    (hl : ∀ x, f (left R S x) = g (left R S x))
    (hr : ∀ y, f (right R S y) = g (right R S y)) : f = g :=
  Algebra.TensorProduct.ext (AlgHom.ext hl) (AlgHom.ext hr)

end
