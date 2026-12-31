module

public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.PrefixKit
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.WinterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.ShuttleFillerClosure

/-!
# Closure: tickets
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

theorem ticketLaw : TicketLaw := by
  have := DayLaw.proved
  have := DG.roofLaw
  have := haveCastLaw
  have := haveCanvasLaw
  have := Test.rfLaw
  have := PIT.Forge.DialLaw.proved
  have := sealLaw
  have := winter
  have := haveMintLaw
  have := haveCoinLaw
  have := havePrismLaw
  have := PIT.bareHand
  have := Filler.law
  exact TicketLaw.activate

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
