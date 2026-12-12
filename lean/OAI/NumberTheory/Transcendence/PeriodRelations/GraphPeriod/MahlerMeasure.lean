module

public import OAI.NumberTheory.Transcendence.Arith.Arch
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Logarithmic Mahler measure: definitions for the graph paper

`malog` is the mean of the real log norm on the product of unit circles.
The domain has Haar probability measure. The value assigned on the zero set is
irrelevant for a nonzero polynomial with coefficients in ℂ since this set
has measure zero; we will prove integrability as well as that fact. The
definition permits any finite number of variables, including zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod

/-- Laurent polynomials in `n` variables. -/
abbrev LPoly (K : Type*) [Semiring K] (n : ℕ) := AddMonoidAlgebra K (Fin n → ℤ)

namespace LPoly

variable {n : ℕ}

/-- Exposed vertex of the support. -/
def vertex {K : Type*} [Semiring K] (p : LPoly K n) (a : Fin n → ℤ) : Prop :=
  a ∈ p.coeff.support ∧ ∃ v : Fin n → ℝ, ∀ b ∈ p.coeff.support, b ≠ a →
    ∑ i, v i * b i < ∑ i, v i * a i

/-- Conjugate coefficients and invert exponents. -/
def star (p : LPoly qbar n) : LPoly qbar n :=
  (p.map (Arith.conjQ.toRingEquiv.toRingHom)).mapDomain Neg.neg

/-- The monomial attached to `a`, evaluated on `z`. -/
def mon {A : Type*} [CommMonoid A] (z : Fin n → Aˣ) (a : Fin n → ℤ) : Aˣ :=
  ∏ i, z i ^ (a i)

/-- Evaluate at units. -/
def eval {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] (z : Fin n → Aˣ) :
    LPoly K n →ₐ[K] A :=
  AddMonoidAlgebra.lift K A (Fin n → ℤ)
    { toFun := fun a => mon z a.toAdd
      map_one' := by simp [mon]
      map_mul' := by simp [mon, zpow_add, Finset.prod_mul_distrib] }

/-- Unit `exp (2πit)`. -/
def toUnit (t : UnitAddCircle) : ℂˣ := (AddCircle.toCircle t).toUnits

end LPoly

/-- Logarithmic Mahler measure. The mean on the unit torus, parametrized by
`(ℝ/ℤ)^n`. -/
def malog {K : Type*} [CommSemiring K] [Algebra K ℂ] {n : ℕ} (p : LPoly K n) : ℝ :=
  ∫ t : Fin n → UnitAddCircle, Real.log ‖LPoly.eval (LPoly.toUnit ∘ t) p‖

namespace LPoly

open MeasureTheory

def MalogRegular {K : Type*} [CommSemiring K] [Algebra K ℂ] {n : ℕ}
    (p : LPoly K n) : Prop :=
  (∀ᵐ t : Fin n → UnitAddCircle, eval (toUnit ∘ t) p ≠ 0) ∧
  Integrable (fun t : Fin n → UnitAddCircle => Real.log ‖eval (toUnit ∘ t) p‖)

/-- Stage after monomial change. Coordinate `0` will be the radial one. -/
structure IsRadial {K : Type*} [Semiring K] {n : ℕ} (p : LPoly K (n+1))
    (a : Fin (n+1) → ℤ) : Prop where
  top : a ∈ p.coeff.support
  bot : 0 ∈ p.coeff.support
  ne_zero : a ≠ 0
  lt_top : ∀ b ∈ p.coeff.support, b ≠ a → b 0 < a 0
  bot_lt : ∀ b ∈ p.coeff.support, b ≠ 0 → 0 < b 0

end LPoly

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod
