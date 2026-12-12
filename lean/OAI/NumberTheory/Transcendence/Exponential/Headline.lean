module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Headline statements for the exponential program

Statements from P3 and P4, also relevant to P2 and P1. Here we just concern ourselves
with π, exponentials and logarithms; the results involving less elementary constants
are stated separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex

/-- P3 thm:headline (first sentence). -/
def EAndPi : Prop :=
  AlgebraicIndependent qbar ![(Real.exp 1 : ℂ), (Real.pi : ℂ)]

/-- P3 thm:headline (second sentence), stated as algebraic independence, i.e.
no nonzero polynomial over `qbar` can vanish on this pair. -/
def ExpAndPi : Prop :=
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 →
    AlgebraicIndependent qbar ![exp β, (Real.pi : ℂ)]

/-- P3 example immediately after thm:headline. -/
def SumAndProduct : Prop :=
  AlgebraicIndependent qbar ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)]

/-- P4 opening sentence. Real powers. -/
def ExpExp : Prop :=
  Transcendental ℚ (Real.exp 1 ^ Real.exp 1) ∧
  Transcendental ℚ ((2 : ℝ) ^ Real.exp 1)

/-- P4 opening display. Real powers. -/
def ExpExpProduct : Prop :=
  ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
    Transcendental ℚ ((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n)

/-- P2 cor:four-exp (part: first sentence). -/
def LogAI.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    AlgebraicIndependent qbar ℓ

/-- P2 cor:four-exp (part: second sentence). -/
def PiAndPrimeLogs : Prop :=
  AlgebraicIndependent qbar (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))

/-- P1 ex:logs, final assertion. -/
def TauAndLogs : Prop :=
  AlgebraicIndependent qbar ![2 * Real.pi * I, ↑(Real.log 2), ↑(Real.log 3)]

/-- P4 remark after thm:explicit. -/
def ExpLogAI.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
  ∀ (β : ℂ), β ∈ qbar → β ≠ 0 →
    AlgebraicIndependent qbar (fun i : Option ι => Option.elim i (exp β) ℓ)

end OAI.NumberTheory.Transcendence.Exponential
