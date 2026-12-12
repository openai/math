module

public import OAI.NumberTheory.Transcendence.Shared.Logs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! P4: examples in the historical introduction and "Exponentiating again". -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex

/-- Both e^e (see `ExpExp`) and e^(e²) are transcendental. -/
def SchneiderSecond : Prop :=
  Transcendental ℚ (Real.exp 1 ^ ((Real.exp 1)^2))

/-- Historical introduction, more generally. -/
def SchneiderGeneral : Prop :=
  ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
    Transcendental ℚ (Real.exp (m * Real.exp 1 + n * (Real.exp 1)^2))

/-- The result on α^{R(e)}, for algebraic nonzero α ≠ 1; every determination. -/
def PowRatFunc : Prop :=
  ∀ (R : RatFunc qbar), (∀ b : qbar, R ≠ RatFunc.C b) →
    ∀ α : qbar, α ≠ 1 → ∀ ℓ : ℂ, exp ℓ = α →
      Transcendental ℚ (exp (ℓ * RatFunc.eval (algebraMap qbar ℂ) (exp 1) R))

/-- Concrete additional examples. -/
def MoreExamples : Prop :=
  Transcendental ℚ (Real.exp (Real.exp 1 + Real.pi)) ∧
  Transcendental ℚ (exp (I * exp 1)) ∧
  Transcendental ℚ (Real.cos (Real.exp 1))

/-- Three-term independence after cor:separation. -/
def ThreeTerms : Prop :=
  LinearIndependent qbar ![1, exp (I * exp 1), exp (I * (exp 1)^2)]


/-- Exponentiating any branch at Y. We present an algebraic function by a polynomial
equation over E(T); for its minimal polynomial, nonconstancy means no constant
root. Branches at Y are the roots after identifying E(T) with E(Y), T ↦ Y. -/
def ExponentiateBranch : Prop :=
  ∀ (E : IntermediateField qbar ℂ), logField ≤ E →
    ∀ (Y : ℂ) (hY : Transcendental E Y) (P : Polynomial (RatFunc E)),
      (∀ b : E, P.eval (RatFunc.C b) ≠ 0) →
      ∀ z : ℂ,
        Polynomial.aeval z (P.map (RatFunc.algEquivOfTranscendental Y hY).toRingHom) = 0 →
        Transcendental ℚ (exp z) ∧
        ∀ a : qbar, a ≠ 1 → ∀ ℓ : ℂ, exp ℓ = a → Transcendental ℚ (exp (ℓ * z))

end OAI.NumberTheory.Transcendence.Exponential
