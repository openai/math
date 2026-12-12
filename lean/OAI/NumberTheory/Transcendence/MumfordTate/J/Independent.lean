module

public import OAI.NumberTheory.Transcendence.Groups.Motion.Independent
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Independent residual image condition

The condition for the corroboration for paper 4 over an extension,
for a geometric class.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups

def ResidualAll (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X →
      ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧ ∃ h : K ≤ L,
        IndependentResidual (X.mt RI.hod) (X.base h).rho

end OAI.NumberTheory.Transcendence.MumfordTate.J
