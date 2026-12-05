module

public import Mathlib.Topology.ContinuousMap.Basic

namespace OAI

namespace Yamabe.Continuation.RationalCohomology

/-- Local continuous sections throughout the base. -/
@[expose] public def HasLocalSections {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] (p : E → Y) : Prop :=
  ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : C(U,E), ∀ u : U, p (s u) = u.val

end Yamabe.Continuation.RationalCohomology

end OAI
