module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Station
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProofClosure

/-!
Station closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

theorem StationLaw.proved : StationLaw := by
  exact @stationLaw DayLaw.proved sealLaw Shuttle.ticketLaw stoveLaw PlusLaw.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
