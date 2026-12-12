module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Decay
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Products
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs

/-!
# Active filtrations and measurement existence

An `ActiveFiltration` has unit length increments, a uniform lower bound on the active
contribution and an interpolation property for horizontal discs. For each degree bound,
`MeasurementExistence` excludes a countable set of exponents. At any remaining positive
exponent below the reserve exponent, every sufficiently large radius admits a measurement.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Growth
open scoped Alphabet

/-- Ladder. Costs here are per single complex-slot layer before meeting the
conjugate, so step length 1. Reserve activation minimum η uses test
exp(−K^β). -/
structure ActiveFiltration [StateSpace.Facts] {ι : Type} (M : DigitScale ι) (β η : ℝ) where
  p : ℕ → FullRegister M Unit
  zero : p 0 = FullRegister.marker M Unit
  anti : Antitone p
  band : ∀ j, (p j).Band 0 1
  cost : ∀ j, (p j).length - (p (j+1)).length = 1
  maxwell : ∀ j, Register.Maxwell M (p j)
  tight : ∀ j, FullRegister.Tight (p j)
  transverse : ∀ j, p j ⊔ Register.conj (p j) = p 0
  resolved : ∀ j, Signs.Resolved (p j ⊓ Register.conj (p j)) (p 0)
  active : ∀ (lo : 0 < β) (j : ℕ), algebraMap ℝ _ η ≤
    Signs.active (p (j+1)) (p j) ((M.K.pow β lo).shade 1)
  disc {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I) :
    Disc (fun z => Register.push (b.see z).val (Register.lineup fun i => p (b.degree i)))

/-- Assembly: the ignition theorem, from any suitable ladder to
measurements. The order of choices allows simultaneously using finitely
many ladders. -/
class MeasurementExistence : Prop where
  measure [StateSpace.Facts] {ι : Type} {M : DigitScale ι} {β' η : ℝ}
    (l : ActiveFiltration M β' η) (h' : β' < 1) (N : ℕ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < β' → β ∉ bad →
        ∀ᶠ R in atTop,
          Nonempty (Measurement M.toScaledFamily M.K (M.K.pow β lo) N R η)

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
