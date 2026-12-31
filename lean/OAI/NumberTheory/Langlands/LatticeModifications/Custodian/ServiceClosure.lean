module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Service.ServiceHall

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem serviceKit : ServiceKit := by
  exact ⟨Service.honors⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
