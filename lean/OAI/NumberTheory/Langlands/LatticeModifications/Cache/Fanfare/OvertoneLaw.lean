module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw.Overtone
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Closeness
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.BellLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! # Closing the OvertoneLaw interface -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

public theorem OvertoneLaw.proved : OvertoneLaw := by
  let := BellLaw.proved
  let := Shuttle.ticketLaw
  let := Emission.Years.SummerLaw.proved
  let := DG.roofLaw
  exact overtone

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
