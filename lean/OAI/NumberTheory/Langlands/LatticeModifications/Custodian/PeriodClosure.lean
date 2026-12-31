module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Restoration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem periodKit : PeriodKit := by
  exact ⟨fun g => g.results⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
