module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.RAM
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Restoration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem recoveryKit : RecoveryKit := by
  exact ⟨fun g j l r a b => by obtain ⟨P, _⟩ := g.palette; exact P.recovery j l r a b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
