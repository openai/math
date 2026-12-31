module

public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
public import OAI.NumberTheory.Langlands.RealizesBL

/-!
# Realized positions of samples
-/

public section

namespace OAI.NumberTheory.Langlands.STFun.LocalTensor

open CategoryTheory.Langlands Geometry.Langlands

open ArithmeticIntersections Arith

variable {R : Arith} {v : R.Place} [v.Central] [SlopeTensor R] [GenericKit.{0}]
  [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {F : STFun v.Tors C} (h : F.LocalTensor)
  (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)

theorem emb_realized (hr : h.RealizesBL) {A : Row R.B} (x : e.system A) :
    ∃ T, Finish.mk T = (((h.rows e k).row A).asCell (h.emb e k x)).val := by
  apply hr
  refine (e.denseRange_pt A).induction_on x (isClosed_closure.preimage ?_) ?_
  · exact EBT.Cell.continuous_val.comp
      (((h.rows e k).row A).asCell.continuous.comp ((h.emb e k).continuous A))
  · intro y
    rw [h.emb_pt e k, Row.val_asCell_point]
    exact subset_closure ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.STFun.LocalTensor
