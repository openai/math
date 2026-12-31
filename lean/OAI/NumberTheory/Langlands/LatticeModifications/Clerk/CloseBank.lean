module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

public theorem bankKit : BankKit := by
  exact @bankProof Custodian.printingKit

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
