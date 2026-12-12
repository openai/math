module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadings


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open ThetaGates Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel
open scoped UpperHalfPlane Alphabet

class Ledger : Prop where
  uniform (l : Level) (b n) :
    ∃ e : l.S ≃ l.A × l.F, ∀ s, (e s).1 = l.read b n s
  ticket [Digit] (l : Level) [Alphabet l.S] (b n) (P : ℕ) (dvd : P ∣ l.N) :
    let r := l.read b n
    let s := l.coarse P
    shannon r - shannon s = 2 * Real.log P ∧
      (unif _).CE r s = 2 * Real.log P + (unif _).CE s r
  cash (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B)
    (L : ℝ) :
    ∃ C : ℝ, ∀ (l : Level) (k : ℝ) (P : ℕ), P ∣ l.N → RadixGauge L k P →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : Frame)
        (v : Voyage τ β k R (l.starts b τ)) [Digit] [Alphabet l.S],
        let h := fun ζ => (unif _).CE (l.coarse P) (l.read b (v.knot ζ))
        Integrable h OAI.Analysis.Harmonic.circleMeasure ∧
        (∀ ζ, 0 ≤ h ζ) ∧
        (∫ ζ, h ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
