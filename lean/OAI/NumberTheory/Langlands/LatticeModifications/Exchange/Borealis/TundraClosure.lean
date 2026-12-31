module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.TundraLaw
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.IrisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: TundraLaw -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

attribute [local instance]
  haveCastLaw
  XP.haveService
  PIT.openWater
  PIT.harborCore
  Oriel.monocleAPI
  DayLaw.proved
  Oriel.whAPI

theorem tundraLaw : TundraLaw := by
  exact Exchange.Tundra.proof

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
