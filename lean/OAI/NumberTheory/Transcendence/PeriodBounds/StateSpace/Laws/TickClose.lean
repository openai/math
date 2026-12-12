module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick

/-!
# Digit shifts and localization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

class TickCloseFacts : Prop where
  shift_close [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ c : ι → ℤ, (∀ i, |(c i : ℝ)| ≤ K * max 1 S) → (x.act (tickDiag c)).Close b S

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
