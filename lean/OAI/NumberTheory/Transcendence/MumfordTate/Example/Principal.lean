module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Period field/ring of a singly generated category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

namespace RSys

open _root_.OAI.NumberTheory.Transcendence.Groups.RSys.Pred
variable {K : IntermediateField ℚ ℂ} {I : Type*}
    {n : Type} [DecidableEq n] [Fintype n] (X : RSys K I n)

lemma periodField_principal :
    X.Principal.periodField = matrixField K X.P :=
  le_antisymm
    (periodField_le_iff.mpr fun _ _ _ _ h => GeneratedBy.matrixField_le h)
    (matrixField_le_periodField X.principal_self)

lemma periodRing_principal :
    X.Principal.periodRing = matrixAlg K X.P :=
  le_antisymm
    (periodRing_le_iff.mpr fun _ _ _ _ h => GeneratedBy.matrixAlg_le h)
    (matrixAlg_le_periodRing X.principal_self)

end RSys

lemma matrixField_hTate :
    matrixField qbar hTate.P = IntermediateField.adjoin qbar {tatePeriod} := by
  apply le_antisymm
  · rw [matrixField_le_iff]
    rintro ⟨⟩ ⟨⟩
    exact IntermediateField.subset_adjoin _ _ rfl
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact matrixField_mem qbar hTate.P () ()

end OAI.NumberTheory.Transcendence.Groups
