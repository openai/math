module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep Effective

/-- Paper 1 Theorem A, geometric assertions. -/
def GeometricAlgorithmTheorem : Prop :=
  GeneratorInput ∧ GeometricAlgorithm comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate
