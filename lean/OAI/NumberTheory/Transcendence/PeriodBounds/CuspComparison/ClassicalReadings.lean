module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrections
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open Arena ThetaGates Filter
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open scoped UpperHalfPlane Alphabet

variable {l : Level} {τ : ℍ} {β : Plane ℝ} {b : ThetaGates.Frame} {k R : ℝ}

/-- The scale convention; we take L ≥ 1. -/
structure RadixGauge (L k : ℝ) (P : ℕ) : Prop where
  large : 1 ≤ k
  low : √k ≤ L * P
  high : P ≤ L * √k

section
variable [Digit] [Alphabet l.S] (A : Arena)

/-- The boundary knots and their center, on the band alphabet. -/
def slips (v : Voyage τ β k R (l.starts b τ)) : Circle → A l.S :=
  fun ζ => A.read (l.read b (v.knot ζ)) 1

def receipt (v : Voyage τ β k R (l.starts b τ)) : A l.S :=
  ThetaGates.center (slips A v)

end

class Postmark : Prop where
  alphabet [Digit] (l : Level) (i j : ℕ)
      (N : l.N = Digit.val ^ i) (M : l.M = Digit.val ^ j) : Alphabet l.S
  lower [Digit] {l : Level} [Alphabet l.S] {τ : ℍ} {β : Plane ℝ}
      {b : ThetaGates.Frame} {k R : ℝ} (v : Voyage τ β k R (l.starts b τ)) (A : Arena) :
    Simple (slips A v) ∧ Lower 0 (receipt A v)
  scale {L k : ℝ} (h : 1 ≤ L) (P : ℕ) (g : RadixGauge L k P) :
    |2 * Real.log P - Real.log k| ≤ 2 * Real.log L
  rates (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B)
      (L : ℝ) (hL : 1 ≤ L) :
    ∃ (C : ℝ) (F : (ℝ → ℝ) → ℝ → ℝ),
      ∀ (l : Level) (k : ℝ) (P : ℕ), P ∣ l.N → RadixGauge L k P →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : ThetaGates.Frame)
      (v : Voyage τ β k R (l.starts b τ)) [Digit] [Alphabet l.S] (A : Arena),
      dist (receipt A v) (A.read (l.coarse P) 1) ≤ √(Real.log k) + C ∧
      ∀ [A.Fold] (m : Meter A) toll, m.Laws k toll →
        ∀ d, m.Quiet 1 (receipt A v) (l.query P τ) d (F toll d)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
