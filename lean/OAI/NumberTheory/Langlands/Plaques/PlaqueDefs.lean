module

public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Marking plaques

The abstract label algebra used to keep finite constructions finite on compact label ranges
and with locally constant behavior in the marking variable.
P4 markings, collapse:weights and P5 mark:aggregate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory Set Topology MulOpposite

/-- Label sets available globally ('large') and for individual tests ('small').
Take `D` on the **entire** label type; invariance conditions (levels) belong
to the plaques themselves. Only small plaques must be realizable for the
physical tests. No countable additivity is assumed at this layer. -/
structure Plaques (J D : Type*) [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] where
  large : Set (Set D)
  small : Set (Set D)
  alg : IsSetAlgebra large
  ring : IsSetRing small
  sub : small ⊆ large
  mono : ∀ {s t}, s ∈ large → t ∈ small → s ⊆ t → s ∈ small
  trans : ∀ {s}, s ∈ large → ∀ j : J, (op j • ·) ⁻¹' s ∈ large
  trans_small : ∀ {s}, s ∈ small → ∀ j : J, (op j • ·) ⁻¹' s ∈ small
  smooth : ∀ {s}, s ∈ large → ∀ᶠ j : J in 𝓝 1, (op j • ·) ⁻¹' s = s
  μ : Set D → ℝ
  nonneg : ∀ {s}, s ∈ large → 0 ≤ μ s
  total : μ univ = 1
  add : ∀ {s t}, s ∈ large → t ∈ large → Disjoint s t → μ (s ∪ t) = μ s + μ t
  invariant : ∀ {s}, s ∈ large → ∀ j : J, μ ((op j • ·) ⁻¹' s) = μ s

namespace Plaques

variable {J D : Type*} [Group J] [MulAction Jᵐᵒᵖ D]

def Fixed (U : Subgroup J) (s : Set D) : Prop :=
  ∀ j ∈ U, (op j • ·) ⁻¹' s = s

def Independent (S : Set J) (s : Set D) : Prop :=
  ∀ j ∈ S, Disjoint s ((op j • ·) ⁻¹' s)

variable [TopologicalSpace J]

/-- A finite invariant coloring. This applies to compact plaques for the aggregate marking
bounds (and to all plaques when finite patterns globally are needed, e.g., cutting). -/
def Colorable (P : Plaques J D) (U : Subgroup J) (S : Set J) : Prop :=
  ∃ k, ∃ s : Fin k → Set D, (∀ i, s i ∈ P.large ∧ Fixed U (s i) ∧ Independent S (s i)) ∧
    (Pairwise fun i j ↦ Disjoint (s i) (s j)) ∧ ⋃ i, s i = univ

end Plaques
end OAI.NumberTheory.Langlands
