module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.Topology.Homotopy.Path

/-! # Represent paths and path classes semialgebraically

We represent paths by semialgebraic formulas, and path classes by
representatives. No homotopy test is implied.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {X : Type} [TopologicalSpace X] [SACode X] {x y : X}

instance repPath : ERep (Path x y) :=
  ⟨fun p => esa p⟩

instance repPathQuotient : ERep (Path.Homotopic.Quotient x y) :=
  .image Path.Homotopic.Quotient.mk

end OAI.NumberTheory.Transcendence.Effective
