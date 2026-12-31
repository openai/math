module

public import OAI.NumberTheory.Langlands.GM.Differentiation
public import OAI.NumberTheory.Langlands.GM.RoyalBasic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.Separable

/-!
# Field derivatives on matrices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open _root_.Matrix
open scoped Kronecker

namespace Diff

variable (d : Diff) {n : Type}

/-- Entrywise derivative. -/
def mat (X : M n ℂ) : M n ℂ := X.map d.extC

theorem mat_apply (X : M n ℂ) (i j) : d.mat X i j = d.extC (X i j) := rfl

theorem mat_star (X : M n ℂ) : d.mat Xᴴ = (d.mat X)ᴴ :=
  Matrix.ext fun _ _ => extC_star ..

variable [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem mat_one : d.mat (1 : M n ℂ) = 0 := by
  ext i j; by_cases i=j <;> simp [mat_apply, one_apply, *]

omit [DecidableEq n] in
theorem mat_mul (X Y : M n ℂ) :
    d.mat (X * Y) = d.mat X * Y + X * d.mat Y := by
  ext i j
  simp only [mat_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  simp only [mul_comm, add_comm]

/-- Right-translated derivative. -/
def drift (g : Gl n ℂ) : M n ℂ := d.mat g.val * g⁻¹.val

theorem mat_val (g : Gl n ℂ) : d.mat g.val = d.drift g * g.val := by
  rw [drift, mul_assoc, Units.inv_mul, mul_one]

theorem drift_one : d.drift (1 : Gl n ℂ) = 0 := by simp [drift,mat_one]

theorem drift_mul (g h : Gl n ℂ) : d.drift (g*h) = d.drift g + adG g (d.drift h) := by
  simp only [drift, adG_apply, Units.val_mul, _root_.mul_inv_rev, mat_mul, add_mul, mul_assoc,
    Units.mul_inv_cancel_left]

theorem drift_inv (g : Gl n ℂ) : d.drift g⁻¹ = -adG g⁻¹ (d.drift g) :=
  eq_neg_of_add_eq_zero_left (by rw [← drift_mul, inv_mul_cancel, drift_one])

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J] in
theorem mat_kronecker (X : M n ℂ) (Y : M J ℂ) :
    d.mat (X ⊗ₖ Y) = d.mat X ⊗ₖ Y + X ⊗ₖ d.mat Y := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [mat_apply,kronecker_apply, Matrix.add_apply, Derivation.leibniz, smul_eq_mul]
  ring

theorem mat_act (s : Shape n J) (g : Gl n ℂ) :
    d.mat (s.act g) = s.da (d.drift g) * s.act g := by
  induction s generalizing g
  case trivial => simp [Shape.act, Shape.da, mat_one]
  case taut => exact mat_val ..
  case tens _ _ h k =>
    rw [Shape.act, Shape.da, mat_kronecker, h, k, add_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, one_mul, one_mul]
  case plus _ _ h k =>
    rw [Shape.act, Shape.da]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← h, ← k]
    ext (i|i) (j|j) <;> simp [mat_apply]
  case dual s h =>
    rw [Shape.act, Shape.da]
    change (d.mat (s.act g⁻¹))ᵀ = _
    rw [h, drift_inv, Shape.da_neg, adG_apply, s.da_conj]
    simp [mul_assoc]

theorem alg_zero {x : ℂ} (h : IsAlgebraic ℚ x) : d.extC x = 0 := by
  have e := d.extC.map_aeval (minpoly ℚ x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ..))

omit [Fintype n] [DecidableEq n] in
theorem mat_zero {P : M n ℂ} (h : ∀ i j, IsAlgebraic ℚ (P i j)) : d.mat P = 0 :=
  Matrix.ext fun i j => d.alg_zero (h i j)

theorem drift_conj {y : Gl n ℂ} (hy : ∀ i j, IsAlgebraic ℚ (y.val i j)) (z) :
    d.drift (z * y * z⁻¹) = d.drift z - adG (z * y * z⁻¹) (d.drift z) := by
  have h : d.drift y = 0 := by rw [drift, mat_zero d hy, zero_mul]
  rw [drift_mul, drift_mul, drift_inv, h, map_zero, add_zero, map_neg]
  simp only [sub_eq_add_neg, adG_apply, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

/-- Differentiated invariance of a projector. -/
theorem mat_commute (s : Shape n J) {P : M J ℂ} (g : Gl n ℂ) (h : Commute (s.act g) P) :
    d.mat P - s.act g * d.mat P * s.act g⁻¹ =
      s.da (d.drift g) * P - P * s.da (d.drift g) := by
  have e := congrArg (fun Y => d.mat Y * s.act g⁻¹) h.eq
  rw [mat_mul, mat_mul, mat_act, mul_assoc _ (s.act g) P, h.eq] at e
  simp only [add_mul,mul_assoc,s.act_mul_inv,mul_one] at e
  rw [mul_assoc (s.act g)]
  exact sub_eq_sub_iff_add_eq_add.mpr e.symm

/-- Differentiated membership, for equations defined over algebraic numbers. -/
theorem mat_fixed (s : Shape n J) {P : M J ℂ}
    (hp : ∀ i j, IsAlgebraic ℚ (P i j))
    (g : Gl n ℂ) (h : s.act g * P = P) :
    s.da (d.drift g) * P = 0 := by
  have e := congrArg d.mat h
  rwa [mat_mul, mat_act, d.mat_zero hp, mul_assoc, h, mul_zero, add_zero] at e

end Diff

end OAI.NumberTheory.Langlands.GM
