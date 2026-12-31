module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Writ
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Retail

import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.EpisodeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure

/-! Year-level closures; depends on upstream closures. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure

open Custodian

attribute [local instance]
  printingKit episodeKit raiseKit periodKit Pillar.wageKit

public theorem linkKit : Period.LinkKit := by
  exact Period.Till.linkKit

public theorem writKit : Period.WritKit := by
  exact Period.writKit

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure
