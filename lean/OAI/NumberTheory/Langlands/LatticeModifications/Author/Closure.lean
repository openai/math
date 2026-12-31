module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Folio
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.SailClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure

/-! Folio closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure

attribute [local instance]
  Pillar.springKit Custodian.periodKit linkKit sailKit

public theorem folioKit : FolioKit := by
  exact Author.folioKit

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure
