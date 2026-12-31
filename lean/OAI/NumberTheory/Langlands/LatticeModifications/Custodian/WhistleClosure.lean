module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Listener

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem whistleKit : WhistleKit := by
  exact ⟨Calendar.Reliable.listens⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
