module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wash
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Restoration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem looseKit : LooseKit := by
  exact ⟨fun l => by obtain ⟨P⟩ := l.palette; exact P.ready⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
