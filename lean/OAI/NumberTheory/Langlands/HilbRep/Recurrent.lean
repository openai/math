module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.Topology.Bases

/-! # Recurrence hypothesis -/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

open Filter Topology TopologicalSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Separable with a subsequence of powers returning strongly,
for every central element. -/
structure Recurrent (V : HilbRep G) : Prop where
  separable : SeparableSpace V
  returns (z : G) : (∀ t, Commute z t) →
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ x : V, Tendsto (fun n => V.ρ (z ^ k n) x) atTop (𝓝 x)

end OAI.NumberTheory.Langlands.HilbRep
