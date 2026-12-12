module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureGeometric
public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

open Groups Deep

/-- Openness: criterion and relative algebraic closure. -/
def OpenCriterion : Prop :=
  ∀ {L : IntermediateField ℚ ℂ} [NumberField L]
  {n : Type} [DecidableEq n] [Fintype n]
  (Y : Sys L n), Geometric comparisonPP L Y →
    let X : HSys n := Y.restrict qbar RI.hod
    HGeometric X ∧
    X.group = Y.mt RI.hod ∧
    Nonempty (Root.Frame X.group) ∧
    (∀ F : Root.Frame X.group, J.IntrinsicOpen Y ↔ F.dGroup (mu X) = ⊤) ∧
    (J.IntrinsicOpen Y → E HGeometric X = comparisonField X)

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
