module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Diophantine approximation measures

* `HasFiniteMeasure`, `FiniteDiophantineType`: fixed degree, negative log modulus
  at most linear in coefficient height. P1, P4 and for `p`-adic tuples P5.
* `HasQuasiMeasure`: fixed degree, negative log modulus at most quasi-polynomial in
  height plus coefficient field degree (P2).
* `HasGrowingMeasure`: growing degree, integer coefficients (P4).
* `HasHybridMeasure` interpolates between the previous two measures and implies both.

Bounds apply to every polynomial with **nonzero value**. The tuple need not be
algebraically independent. We apply these notions to finite tuples. We define types
on *sets*, e.g. fields, by requiring the measure on each finite tuple therein,
without any extra uniformity.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

section Fixed
variable {K : Type*} [NormedField K] [CharZero K]

/-- P4 fixed-degree estimate (at a tuple). Coefficients may lie in varying
number fields of bounded degree. The height `affineHeight f.coeff / Real.log 2`
is in bits. -/
def HasFiniteMeasure {ι : Type*} (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
    f.totalDegree ≤ d → jointDegree f.coeff ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-C * (1 + affineHeight f.coeff / Real.log 2)) ≤ ‖aeval x f‖

/-- P4 finite Diophantine type. -/
def FiniteDiophantineType (s : Set K) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → K), (∀ i, x i ∈ s) → HasFiniteMeasure x

end Fixed

variable {ι : Type*}

/-- P2 bound. -/
def HasQuasiMeasure (x : ι → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 2 ≤ C ∧ ∀ f : MvPolynomial ι qbar,
    f.totalDegree ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (C *
      Real.logb 2 (2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / Real.log 2) ^ C))) ≤
      ‖aeval x f‖

def QuasiDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasQuasiMeasure x

/-- P4 growing-degree bound. -/
def HasGrowingMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
    (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2:ℝ)^J) → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖

def GrowingDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasGrowingMeasure x

def HasHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J →
    affineHeight f.coeff ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖

def HybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasHybridMeasure x

/-- Variant of `HasHybridMeasure` that also implies `HasFiniteMeasure`. -/
def HasLinearHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C)) * (1 + affineHeight f.coeff)) ≤ ‖aeval x f‖

def LinearHybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasLinearHybridMeasure x

end OAI.NumberTheory.Transcendence.Arith
