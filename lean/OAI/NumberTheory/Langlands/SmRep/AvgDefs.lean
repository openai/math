module

public import OAI.NumberTheory.Langlands.SmRep.Defs

/-!
# Averaging operator

The API in Avg proves existence/uniqueness for compact subgroups.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable (π : SmRep G) (K : Subgroup G)

structure IsAverage (e : π →ₗ[ℂ] π) : Prop where
  leftInvariant (k : G) (hk : k ∈ K) (x : π) : π.ρ k (e x) = e x
  rightInvariant (k : G) (hk : k ∈ K) (x : π) : e (π.ρ k x) = e x
  identity (x : π) (hx : x ∈ π.fixed K) : e x = x

open scoped Classical in
def avg : π →ₗ[ℂ] π :=
  if h : ∃ e, π.IsAverage K e then h.choose else 0

end OAI.NumberTheory.Langlands.SmRep
