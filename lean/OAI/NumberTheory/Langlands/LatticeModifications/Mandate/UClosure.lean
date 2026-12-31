module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.ULaw
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Earn
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.PierClose
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! Closure of UnaryLaw via Pier, Till, Writ closures. Depends on those closures. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

attribute [local instance]
  Author.Closure.linkKit Author.Closure.writKit Custodian.printingKit Teller.Close.pier

public theorem unaryLaw : UnaryLaw := by
  exact earn

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
