module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Defs
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Realization in endomorphism algebras

Identifies row vectors with the tuple of matrices, and hence the row space with the direct
sum of each constituent with multiplicity its dimension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K]
variable (R : Rows G K) {I : Type}

/-- Realization on a product of matrix algebras. -/
structure Realization (X : I → FRep K G) where
  equiv : (R.ι → K) ≃ₗ[K] ∀ i, Module.End K (X i)
  equiv_row (g : G) (i : I) : equiv (R.row g) i = (X i).ρ g

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
