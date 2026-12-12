module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.AbsoluteDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.RelationDefs


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

/-- Conclusions on groups, components, component field,
semisimplicity of the Galois representations in the pure case,
stable subspaces, absoluteness for Hodge vectors and subobjects,
period closures and torsors, equations and elimination assertion.
Also transcendence degrees and tests for the Hodge property. -/
structure Results (geo : GeoPred) (t : Sys ⊥ Unit) : Prop where
  comparison : AllSys geo (fun _ _ _ _ _ X => X.ComparisonResults)
  absolute : AbsolutenessAll geo
  relations : AllSys geo (fun _ _ _ _ _ X => X.Relations (t.base bot_le))

/-- Assembly node to deduce the conclusions from the core comparison. -/
def ResultsTheorem : Prop :=
  ∀ geo t, Basic geo t → ComparisonAll geo → Results geo t

end OAI.NumberTheory.Transcendence.MumfordTate.G
