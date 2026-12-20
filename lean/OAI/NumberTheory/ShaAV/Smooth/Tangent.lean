module

public import OAI.NumberTheory.ShaAV.PV.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tangent spaces

We model a projective tangent space concretely by vectors in an affine coordinate
hyperplane annihilating the derivatives of all homogeneous vanishing polynomials.
-/

@[expose] public section
noncomputable section

namespace SAV

section Differential

variable {σ : Type*} [Fintype σ]
open MvPolynomial

/-- Differential of a polynomial at a point. -/
def dPol (f : MvPolynomial σ ℂ) (z : σ → ℂ) : (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i * eval z (pderiv i f)
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_assoc, Finset.mul_sum]

theorem dPol_apply (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    dPol f z v = ∑ i, v i * eval z (pderiv i f) := rfl

end Differential

namespace PV

/-- Tangent vectors in chart `i`. Use when `X.coord x i ≠ 0`. -/
def tangent (X : PV) (x : X) (i : X.ι) : Submodule ℂ (X.ι → ℂ) where
  carrier := {v | v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
    f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ai, ha⟩ ⟨bi, hb⟩
    refine ⟨by simp [ai, bi], fun d f hf hv => ?_⟩
    rw [map_add, ha d f hf hv, hb d f hf hv, zero_add]
  smul_mem' := by
    rintro c a ⟨ai, ha⟩
    refine ⟨by simp [ai], fun d f hf hv => ?_⟩
    rw [map_smul, ha d f hf hv, smul_zero]

theorem mem_tangent (X : PV) {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0 :=
  Iff.rfl

end PV
end SAV
