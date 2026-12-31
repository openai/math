module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TravelLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TravelProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Atlas
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.JourneyLaw.CloseJourney
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.CloseStation
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TicketLaw.TicketLawClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.ScopeLaw.CloseScope
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear

open PIT Emission Antennas

theorem TravelLaw.proved : TravelLaw := by
  have := JourneyLaw.proved
  have := StationLaw.proved
  have := TicketLaw.proved
  have := Gear.ScopeLaw.proved
  have := bareDepotLaw
  have := enlargeOk
  have := enlargeSquareOk
  have := DayLaw.proved
  have := Lab.BookLaw.proved
  have := sealLaw
  have := roadLaw
  exact travelLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
