module

public import OAI.NumberTheory.Langlands.UltralimitEmbedding
public import OAI.NumberTheory.Langlands.ULPlan.ColumnsKernel

/-!
# Lift columns to the unlimited ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

theorem up_columns {J : Type*} [Finite J] (X : P.cat) (p : ∀ i, Sb (copies J (X.rep i))) :
    P.up.columns (P.columns X p) = (U.huge P.weight).columns (P.up X) p := by
  obtain ⟨Y, f, rfl⟩ := P.columns_exists_ker_desc p
  rw [P.columns_ker_desc, P.up.columns_ker_desc P.up_exact]
  simp only [P.up_map]
  exact ((U.huge P.weight).columns_ker_desc (P.up X) (P.up Y) f).symm

end OAI.NumberTheory.Langlands.ULPlan
