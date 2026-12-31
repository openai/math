module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TwinProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling

/-!
# Closure: twin daywheels
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

theorem Twin.law : Twin.Law := by
  have := DayLaw.proved
  have := DG.roofLaw
  have := haveCastLaw
  have := haveCanvasLaw
  have := Test.rfLaw
  have := PIT.Forge.DialLaw.proved
  have := PIT.gridLaw
  have := PIT.Forge.wheelLaw
  exact Twin.activate

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
