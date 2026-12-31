module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-!
# DayPlusLaw closure
Via shared crate and TicketLaw, see Scenery.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem DayPlusLaw.proved : DayPlusLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := Lab.BookLaw.proved
  have := DayLaw.proved
  have := Shuttle.ticketLaw
  exact dayPlusLaw

end OAI.NumberTheory.Langlands.LatticeModifications
