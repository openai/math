module

public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-! # Arithmetic variant of K-intersection -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

/-- Paper 1, thm:K-intersection in the arithmetic setting:
tensor subcategories of the geometric systems over a fixed number field.
As in the archimedean case the assertions include regularity for inclusions. -/
def ArithmeticIntersection : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
    (Geometric Deep.comparisonPP K).HasIntersection

end OAI.NumberTheory.Transcendence.MumfordTate.K
