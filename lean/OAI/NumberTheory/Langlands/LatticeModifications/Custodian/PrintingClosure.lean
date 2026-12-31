module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem printingKit : PrintingKit := by
  exact ⟨PlainPage.ofOrd, PlainPage.ofSteps, Printing.claims⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
