module

public import OAI.NumberTheory.Langlands.CompactUnitary
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Output of the Paper 8 arithmetic height argument

Field of traces and scaled characteristic polynomials, integrality and
coefficient bounds, needed by the residue and chamber arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Polynomial

/-- One common bound for logarithmic house. -/
def heightBound (B : ℝ) (p : Nat.Primes) : ℝ :=
  B * Real.log p.val ^ (1.01 : ℝ)

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Arithmetic data at all good primes of the enlarged representation.
Correction exponent `d` nonnegative integer, as in the manuscript.

For instance, `root_integral` treats all roots and also their inverses
(because the two characteristic polynomials agree).
For conjugate bounds on roots one can use Cauchy's bound with `coeff_le`. -/
structure HeightPack (τ : URep K) (d : ℕ) (good : Nat.Primes → Prop)
    (h : Nat.Primes → K) where
  /-- Common real number field. -/
  E : IntermediateField ℚ ℝ
  finiteDimensional : FiniteDimensional ℚ E
  sqrt_two : Real.sqrt 2 ∈ E
  /-- Constant for logarithmic house estimates. -/
  B : ℝ
  B_pos : 0 < B
  t : Nat.Primes → ℤ → E
  t_eq {p} : good p → ∀ j, ((t p j : ℝ) : ℂ) = τ.char (h p ^ j)
  trace_integral {p} : good p → IsIntegral ℤ ((p.val : E) ^ d * t p 1)
  trace_le {p} : good p → ∀ σ : E →ₐ[ℚ] ℂ,
    ‖σ ((p.val : E) ^ d * t p 1)‖ ≤ Real.exp (heightBound B p)
  poly : Nat.Primes → Polynomial E
  charpoly {p} : good p → ((p.val : ℂ) ^ d • τ.ρ (h p)).charpoly =
    (poly p).map ((algebraMap ℝ ℂ).comp (algebraMap E ℝ))
  charpoly_inv {p} : good p → ((p.val : ℂ) ^ d • τ.ρ ((h p)⁻¹)).charpoly =
    (poly p).map ((algebraMap ℝ ℂ).comp (algebraMap E ℝ))
  coeff_integral {p} : good p → ∀ i, IsIntegral ℤ ((poly p).coeff i)
  coeff_le {p} : good p → ∀ i (σ : E →ₐ[ℚ] ℂ),
    ‖σ ((poly p).coeff i)‖ ≤ Real.exp (heightBound B p)
  root_integral {p} : good p → ∀ α ∈ (τ.ρ (h p)).charpoly.roots,
    IsIntegral ℤ ((p.val : ℂ) ^ d * α)
  root_inv_integral {p} : good p → ∀ α ∈ (τ.ρ (h p)).charpoly.roots,
    IsIntegral ℤ ((p.val : ℂ) ^ d * α⁻¹)

end OAI.NumberTheory.Langlands.GaloisReciprocity
