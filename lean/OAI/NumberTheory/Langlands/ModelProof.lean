module

public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.Law.Step
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! # Model APIs by step semantics -/

public section
namespace OAI.NumberTheory.Langlands

variable [Serre.Available.{0}]

theorem UFrame.rankedDiag_external {I : Type} (U : UFrame I)
    (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] :
    (U.rankedDiagT A).External :=
  Law.step_realizable _

theorem Law.proveModel : ModelAPI where
  model {C A} _ _ _ _ {_} h := by
    obtain ⟨I,U,F,ci,v⟩ := h.step
    exact ⟨_,_,_,_,inferInstance,inferInstance,U.rankedDiagT A,F,U.rankedDiag_external A,
      U.rankedDiag_scales A,v.symm⟩

theorem Law.proveCalc : Calc where
  represent {A C} _ _ _ _ {_} h := by
    obtain ⟨I,U,F,-,v⟩ := h.step
    exact ⟨_,_,_,_,inferInstance,U.rankedDiagT A,F,U.rankedDiag_scales A,v.symm⟩

end OAI.NumberTheory.Langlands

