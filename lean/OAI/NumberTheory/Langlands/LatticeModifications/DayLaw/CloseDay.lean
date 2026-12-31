module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.EntryTwilight
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEvening
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-!
# DayLaw closure
Via Twilight + Evening closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem DayLaw.proved : DayLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := Probe.Closure.wiresPricingAPI
  have := Test.rfLaw
  have := havePackLaw
  have := PIT.Forge.DialLaw.proved
  have := ZenithLaw.proved
  have := clearFilmLaw
  have := haveEveningLaw
  exact dayLaw

end OAI.NumberTheory.Langlands.LatticeModifications
