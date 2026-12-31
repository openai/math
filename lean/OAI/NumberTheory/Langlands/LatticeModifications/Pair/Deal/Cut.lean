module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal

/-! Cut down to a mask. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  (d : Deal x y M) (Ω : M)

abbrev cut : Deal x y M where
  ker i j w := d.ker i j (Ω ⊓ w)
  mass i j w := d.mass i j (Ω ⊓ w)

theorem cut_swap : (d.cut Ω).swap = d.swap.cut Ω := rfl

private theorem cut_batchL : (d.cut Ω).batchL = d.batchL.cut Ω := by
  refine congrArg₂ Deal.mk ?_ ?_
  all_goals funext i j w; cases i <;> rfl

private theorem cut_batchR : (d.cut Ω).batchR = d.batchR.cut Ω := by
  refine congrArg₂ Deal.mk ?_ ?_
  all_goals funext i j w; cases j <;> rfl

theorem cut_batch : (d.cut Ω).batch = d.batch.cut Ω := by
  rw [batch, cut_batchR, cut_batchL]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
