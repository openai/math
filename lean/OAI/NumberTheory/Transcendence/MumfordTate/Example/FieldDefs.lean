module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Shape
public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs

/-!
# Field conclusions about the logarithms system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Groups

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def baseTau : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {tatePeriod}

/-- Period field conclusions from paper 1 §K.
Will be instantiated with `p` the pure category. -/
structure FieldResult (p : RSys.Pred qbar HT) (logs : ι → ℂ) : Prop where
  system_field : matrixField qbar (system logs).P =
    IntermediateField.adjoin qbar (Set.range (row logs))
  graded_field : matrixField qbar (graded ι).P = baseTau
  graded_category : (graded ι).Principal = hTate.Principal
  intersection : (system logs).Principal ⊓ p = hTate.Principal
  disjoint : IntermediateField.LinearDisjointOver baseTau
      (IntermediateField.adjoin qbar (Set.range (row logs))) p.periodField
  independent_tau : AlgebraicIndependent baseTau logs
  independent_pure : AlgebraicIndependent p.periodField logs

end OAI.NumberTheory.Transcendence.MumfordTate.Example
