module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Spec

/-! # Lifting result in a form uniform in the choice of adelic description -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J

/-- For *every* correct description, one has the lift with
the reported cover. -/
def Every (geo : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X →
    ∀ r : Report n, CorrectFor X r →
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : X.componentField ≤ L),
      HasLift r.cover (fun p g => (X.base (X.le_componentField.trans h)).rhoAdic p g)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
