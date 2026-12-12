module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period

/-!
# Field and ring of 1-motive periods

Including the equivalence of using actual 1-motives or generated comparison systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys.Pred

abbrev R1 := IsOneMotivic.periodRing

abbrev F1 := IsOneMotivic.periodField

lemma R1_eq : R1 = OneMotivicGenerators.periodRing :=
  periodRing_generate _

lemma F1_eq : F1 = OneMotivicGenerators.periodField :=
  periodField_generate _

lemma F1_le_iff {F : IntermediateField qbar ℂ} :
    F1 ≤ F ↔
    ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : HSys n⦄ ⦃M : OneMotive qbar⦄,
      M.Realizes X → ∀ i j, X.P i j ∈ F := by
  rw [F1_eq, periodField_le_iff]
  simp only [OneMotivicGenerators, matrixField_le_iff, forall_exists_index]

lemma F1_eq_adjoin : F1 = IntermediateField.adjoin qbar
    {z | ∃ (M : OneMotive qbar) (n : FI) (X : HSys n), M.Realizes X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · exact F1_le_iff.mpr (fun n _ _ X M h i j =>
      IntermediateField.subset_adjoin _ _ ⟨M,.of n,X,h,i,j,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_,_,_,h,i,j,rfl⟩
    exact F1_le_iff.mp le_rfl h i j

end OAI.NumberTheory.Transcendence.MixedTate
