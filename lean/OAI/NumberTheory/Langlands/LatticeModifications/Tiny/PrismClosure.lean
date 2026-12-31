module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Prism
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Surface
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

attribute [local instance]
  haveMintLaw Test.rfLaw DayLaw.proved PIT.Forge.DialLaw.proved
  haveCastLaw haveCanvasLaw Teller.Close.login Teller.Close.deposit Shuttle.ticketLaw

public theorem prism : Prism := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ fin pos
  exact sunReady h fin pos

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
