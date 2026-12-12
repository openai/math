module

public import Mathlib.Computability.Partrec
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs

/-!
# Algorithmic output for Theorem C

The input and output are concrete lists and products of integers and
naturals, with the standard Mathlib encodings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective MvPolynomial

/-- A computable function giving a list of all exceptional-curve equations,
and one rational equation for their union (the product). In two variables:
the open part of the plane has first coordinate nonzero.

Conventions from `Transcendence.Effective.ExternalCodes`:
* `RatCode` is numerator and denominator (denominator 0 codes rational 0).
* `ComplexCode` gives real and imaginary parts separately as real algebraic
  numbers (polynomial, isolating interval).
* `PolyCode` is a list of terms (variable indices and coefficient code).
-/
def CanCompute {K : Type} [Field K] [Algebra ℚ K] (toQbar : K ≃ₐ[ℚ] qbar)
    (bad : ℝ → Set (MvPolynomial (Fin 2) K)) : Prop :=
  ∃ f : RatCode → PolyCode RatCode × List (PolyCode ComplexCode),
    Computable f ∧
    ∀ c, 1 < decodeRat c →
      let q := decodePoly decodeRat 2 (f c).1
      let ps := (f c).2.map (decodePoly (toQbar.symm ∘ decodeComplex) 2)
      map (algebraMap ℚ K) q = ps.prod ∧
      (∀ p, p ∈ ps ↔ p ∈ bad (decodeRat c)) ∧ ps.Nodup ∧
      (∀ t ∈ (f c).1, ∀ i ∈ t.1, i < 2) ∧
      (∀ l ∈ (f c).2, ∀ t ∈ l,
        ((∀ y, t.2.1.describes y ↔ y = (decodeAlg t.2.1 : ℝ)) ∧
         (∀ y, t.2.2.describes y ↔ y = (decodeAlg t.2.2 : ℝ))) ∧
        ∀ i ∈ t.1, i < 2)

end OAI.NumberTheory.Vojta.Unbounded.Four
