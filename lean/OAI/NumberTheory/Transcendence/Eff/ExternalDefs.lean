module

public import OAI.NumberTheory.Transcendence.Eff.Coefficients
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Code formats for algorithms

Use Mathlib `Partrec` with its standard `Primcodable` instances:
products and lists over naturals and integers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

attribute [local instance 2000] Effective.realCharZero Effective.algebraicFieldSubsemiring
  Effective.realAlgebraicFieldSubsemiring

open scoped Classical

/-- Rational number: numerator and denominator (zero denominator decodes to zero). -/
abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

/-- Real algebraic number: rational polynomial, constant coefficient first,
and endpoints of a rational open interval isolating one real algebraic root.
Invalid codes decode to zero. -/
abbrev AlgCode := List RatCode × RatCode × RatCode

abbrev ComplexCode := AlgCode × AlgCode

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ :=
  if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then
    h.exists.choose
  else 0

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩

def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

/-- Sum of terms. Each term gives a list of variable indices (repeat for powers)
and a coefficient code. A variable index out of range is interpreted as zero
(i.e., that term drops out). -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective
