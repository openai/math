module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketCompiler
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateCriteria

/-!
# ApproximationWitness service

This small step file is separate because it depends on an
additional package of geometric API, not needed by clients.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds Filter OAI.NumberTheory.Transcendence.Schanuel.Presentation

lemma earnings_pilot {ι J K : Type} [Fintype J] [Field K] [OperatorBounds]
    (C : PriceSystem ι) [CompleteSpace C.fire.Top]
    (p : ι → Port J K C.fire)
    {c : ℝ} {X : Reg ι} {g : Fleet J K X}
    (h : ∀ᶠ i in C.U, (p i).Rated (C.t i) c (g i)) :
    Earnings C (pilot C.mood p) c X g :=
  (Mov.act_hedge C _ (eventually_and.mpr (pilot_on h))).symm

theorem EvaluationScale.Paid.of_prerequisites : EvaluationScale.Paid := by
  intro _ _ _ _ _ _ C _ _ p _ _ _ h
  exact earnings_pilot C p h

theorem PairApproximation.of_prerequisites [CommonInput] (h : EvaluationScale.Paid) : PairApproximation :=
  pairApproximation h

end OAI.NumberTheory.Transcendence.VolumeComparison
