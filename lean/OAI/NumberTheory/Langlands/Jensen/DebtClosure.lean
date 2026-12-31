module

public import OAI.NumberTheory.Langlands.Jensen.Debt
import OAI.NumberTheory.Langlands.Jensen.Flue.Legal.DebtSample
import OAI.NumberTheory.Langlands.Rack.DebtClosure
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure

/-! # Debt transfer -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

attribute [local instance] Rack.debtAPI primitiveWorks

theorem debtTransfer : DebtTransfer := by
  constructor
  intros K n u a c I J D t r C t' r' F f σ S T hc l hr U hU g hg g' ht hk h
  exact PrimitiveWorks.on hc hU (fun a => ht a) (fun a => hk a) (hr.finances_sample hU hg h)

end OAI.NumberTheory.Langlands.Jensen
