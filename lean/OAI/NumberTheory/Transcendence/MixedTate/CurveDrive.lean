module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Groups.MatrixField

/-!
# Quantitative input on curve periods

Capture any finite list in the field of a single drive comparison matrix
with polynomial gate thresholds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P

end OAI.NumberTheory.Transcendence.MixedTate
