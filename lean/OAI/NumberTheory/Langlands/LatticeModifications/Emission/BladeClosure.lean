module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Muse
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CodePair
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Assemble
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # BladeLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

attribute [local instance]
  Emission.haveHallLaw
  DayLaw.proved
  haveCanvasLaw
  haveCastLaw
  Test.rfLaw
  Emission.bareDepotLaw
  havePrismLaw
  haveMintLaw
  sealLaw
  PIT.bareHand
  PIT.pairMintLaw
  PIT.Forge.DialLaw.proved

theorem bladeLaw : BladeLaw := by
  exact Emission.assembleBlade

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
