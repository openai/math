module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Single
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.SingleProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.AnnualProof

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

theorem singleLaw : SingleLaw := by
  exact single annual

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
