module

public import OAI.NumberTheory.Langlands.UFrame.SeqCat
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Constant sequence functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac


variable {I : Type*} (U : UFrame I) (C : Ac) [Abel C] [Tensor C]
    [Measured C] [TensorMeasured C]

/-- The strict tensor diagonal. -/
@[instance_reducible]
def diagT : TFun C (U.SeqCat (fun _ => C)) :=
  (U.seqSub _).liftT (.pi fun _ => .id C) fun _ => ⟨_,.of_forall fun _ => le_rfl⟩

end OAI.NumberTheory.Langlands.UFrame
