module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom

/-! # Lie algebra of a subgroup -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Tangent Lie algebra to a closed subgroup. -/
def tangent (S : Subgroup G) : LieSubalgebra ℝ (LieAlg G) :=
  (map S.subtypeₜ).range

lemma map_subtype_mem_tangent (S : Subgroup G) (x : LieAlg S) :
    map S.subtypeₜ x ∈ tangent S :=
  ⟨x, rfl⟩

end OAI.NumberTheory.Langlands.LieAlg
