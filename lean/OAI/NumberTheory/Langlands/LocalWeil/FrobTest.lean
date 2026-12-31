module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.DegreeTest

/-!
# Intrinsic description, nonarchimedean local Weil

The pair (underlying Galois element, degree) is a closed embedding to the product
with discrete ℤ, onto precisely the pairs satisfying `FrobTest`. Thus together with
multiplicativity, these properties characterize the topology and group structure,
including the arithmetic Frobenius = +1 convention, without needing details of
the construction of the residue degree.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem pair_test :
    IsClosedEmbedding (fun w => (toGalois K w, degree K w)) ∧
    Function.Injective (toGalois K) ∧
    ∀ (σ : AbsGal K) (n : ℤ),
      ((∃ w, toGalois K w = σ ∧ (degree K w).toAdd = n) ↔ FrobTest K n σ) := by
  refine ⟨isClosedEmbedding_toGalois_degree K, injective_toGalois K, fun σ n => ?_⟩
  rw [← AbsGal.degree_test]
  exact ⟨by rintro ⟨w,rfl,rfl⟩; exact degree_toGalois w, exists_lift_na σ n⟩

end LocalWeil
end OAI.NumberTheory.Langlands
