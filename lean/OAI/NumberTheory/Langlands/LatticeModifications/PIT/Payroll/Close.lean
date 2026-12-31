module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Write
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.Serre.AbelClosure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

theorem write {I D ι : Type} {M : Machine I} [AddCommGroup D] {o : Office M D}
    {e : Edict M D ι} {B} :
    Ward e.st o.duo e.head B → e.Basic →
    o.Approves e.st e.st.Open e.head e.toOrders → HarborWrites e o := by
  have := PIT.raiseKit
  exact writeKey

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
