module

public import OAI.NumberTheory.Langlands.WireSys.UL.ULAttained
import OAI.NumberTheory.Langlands.RankUL.ULCompleteInput

/-!
# Completeness and attainment from inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


open Filter

namespace UL

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} {S : I → WireSys C}
  {T : WireSys C} (Q : UL U S T)
include Q

theorem complete_of_inputs [∀ i, (S i).Complete] : T.Complete :=
  Q.toRankUL.complete_of_complete

theorem attained [∀ i, (S i).Attained] : T.Attained := by
  have := Q.complete_of_inputs
  exact Q.attained_of_complete (Eventually.of_forall fun _ => inferInstance)

end UL
end OAI.NumberTheory.Langlands.WireSys
