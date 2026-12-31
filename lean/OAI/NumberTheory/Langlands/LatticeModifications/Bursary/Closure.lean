module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.Serre.AbelClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

theorem loanBank : LoanBank := by
  exact @bank Serre.available PIT.openWater

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
