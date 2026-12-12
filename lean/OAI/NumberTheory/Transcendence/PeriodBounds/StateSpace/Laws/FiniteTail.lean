module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# One-sided finite tail estimates in *Arithmetic estimates* §E.5 — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace DigitBand

class FiniteTailLaw : Prop where
  tail_estimates [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ (B : DigitBand ι) (j : ℤ) {x y : A (Labels B)}, Arena.Caps t.l t.u x → Arena.Caps t.l t.u y →
      ((B.Tails t a .high j x ∨ B.Tails t a .high j y) →
        B.Tails t b .high j (Arena.highOut x y)) ∧
      (B.Tails t a .high j x → B.Tails t a .high j y →
        B.Tails t b .high j (Arena.lowOut x y)) ∧
      ((B.Tails t a .low j x ∨ B.Tails t a .low j y) →
        B.Tails t b .low j (Arena.lowOut x y)) ∧
      (B.Tails t a .low j x → B.Tails t a .low j y →
        B.Tails t b .low j (Arena.highOut x y))

export FiniteTailLaw (tail_estimates)

class FiniteTailFacts : Prop where
  finiteTailLaw : FiniteTailLaw

attribute [instance] FiniteTailFacts.finiteTailLaw

end DigitBand
end OAI.NumberTheory.Transcendence.PeriodBounds
