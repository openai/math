module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Split

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

variable {W : Type*} [GateSystem W] {A : W → Type*} [Wires A]
variable {Q K R L : W}

/-- Product states. -/
def products : Set (A (Q ◇ K)) := {x | ∃ (q : A Q) (k : A K), x = q ⊠ k}

variable [∀ X, MetricSpace (A X)]
abbrev part : A (Q ◇ K) → A (Q ◇ K) := project products

end OAI.NumberTheory.Transcendence.PeriodBounds.Split
