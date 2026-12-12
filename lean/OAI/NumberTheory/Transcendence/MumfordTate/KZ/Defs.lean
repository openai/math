module

public import OAI.NumberTheory.Transcendence.Eff.Coefficients
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Kontsevich–Zagier periods

The integral-presentation definition used throughout the project
(Paper 1 § computing all period relations).

Our semialgebraic domains need not be open. Integrability means Lebesgue
integrability. As usual, the value assigned to the integrand on the zero
set of the denominator doesn't matter, since that set is null. We use
Lean's convention of division-by-zero giving zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

attribute [local instance 2000] Effective.realCharZero Effective.algebraicFieldSubsemiring
  Effective.realAlgebraicFieldSubsemiring

open MeasureTheory

/-- The real algebraic numbers. -/
abbrev realAlg : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- A Kontsevich–Zagier presentation for a real number. Domain given in
disjunctive normal form by tests for positivity or nonpositivity of
polynomials. Equality, negation, etc. can of course be expressed. -/
structure Presentation (n : ℕ) where
  region : List (List (MvPolynomial (Fin n) realAlg × Bool))
  numerator : MvPolynomial (Fin n) realAlg
  denominator : MvPolynomial (Fin n) realAlg

namespace Presentation

variable {n : ℕ} (p : Presentation n)

/-- The semialgebraic domain. Test with tag `true`: require positive value;
with `false`: require nonpositive value. -/
def domain : Set (Fin n → ℝ) :=
  {x | ∃ clause ∈ p.region, ∀ (test : MvPolynomial (Fin n) realAlg × Bool),
    test ∈ clause → (0 < MvPolynomial.aeval x test.1 ↔ test.2 = true)}

def integrand (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.aeval x p.numerator / MvPolynomial.aeval x p.denominator

/-- Valid KZ input: the rational function has nonzero denominator polynomial,
and the integral is absolutely convergent. Values of a presentation not
asserted valid should be ignored. -/
def Valid : Prop :=
  p.denominator ≠ 0 ∧
  IntegrableOn p.integrand p.domain volume

/-- The value presented, via Lebesgue integration. -/
def value : ℝ :=
  ∫ x in p.domain, p.integrand x ∂volume

end Presentation

/-- A KZ integral in n variables. -/
def IsRealPeriodIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ p : Presentation n, p.Valid ∧ p.value = x

/-- A number with a KZ integral presentation. -/
def IsRealPeriod (x : ℝ) : Prop :=
  ∃ n, IsRealPeriodIn n x

/-- The Kontsevich–Zagier period ring in ℂ. Equivalently, both real and
imaginary parts satisfy `IsRealPeriod`; see `RingDescription`. -/
def periodRing : Subalgebra qbar ℂ :=
  Algebra.adjoin qbar (Complex.ofReal '' {x | IsRealPeriod x})

/-- The corresponding period field inside ℂ. -/
def periodField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar (periodRing : Set ℂ)

/-- The equivalence between generation by KZ integrals and direct KZ presentations. -/
def RingDescription : Prop :=
  ∀ z : ℂ, z ∈ periodRing ↔ IsRealPeriod z.re ∧ IsRealPeriod z.im

end OAI.NumberTheory.Transcendence.KZ
