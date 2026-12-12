module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Strong
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Lifting over a totally imaginary extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J

/-- As in `Every`; moreover over a totally imaginary field
(no real places). -/
def EveryTI (geo : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X →
    ∀ r : Report n, CorrectFor X r →
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : X.componentField ≤ L),
      NumberField.IsTotallyComplex L ∧
      HasLift r.cover (fun p g => (X.base (X.le_componentField.trans h)).rhoAdic p g)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
