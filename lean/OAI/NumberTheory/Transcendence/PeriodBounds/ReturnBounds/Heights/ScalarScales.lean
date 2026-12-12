module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
public import Mathlib.Analysis.Polynomial.Norm

/-!
# Good scales for a transcendental coordinate

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Polynomial Real

def eighth : ℝ := 1 / 8

/-- Separation at a single scale, for all polynomials within both bounds. -/
def Clear {F : Type} [NormedField F] (z : F) (K : ℝ) : Prop :=
  ∀ P : ℤ[X], P ≠ 0 →
    P.natDegree ≤ K ^ eighth → log P.supNorm ≤ K ^ eighth →
    exp (-(K ^ (1 - eighth))) < ‖aeval z P‖

/-- Existence of infinitely many good scales. -/
def GoodScales (F : Type) [NormedField F] [CharZero F] : Prop :=
  ∀ z : F, Transcendental ℚ z →
    ∃ s : Stage, s.Dyadic ∧ StrictMono s.k ∧ ∀ n, Clear z (s.k n)

structure Scalar : Prop where
  root_height {F : Type} [Field F] [CharZero F] (P : F[X]) (hne : P ≠ 0)
      (ha : ∀ i, IsAlgebraic ℚ (P.coeff i)) (x : F) (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧ Arith.height x ≤ Arith.projectiveHeight P.coeff + log 2
  arch : GoodScales ℂ
  padic (p : ℕ) [Fact p.Prime] : GoodScales ℂ_[p]

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
