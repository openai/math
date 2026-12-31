module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bearing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# PIT.Forge.DialLaw closure
Via Bearing + Grid Closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem PIT.Forge.DialLaw.proved : PIT.Forge.DialLaw := by
  have := DG.roofLaw
  have := PIT.gridLaw
  have := PIT.tintLaw
  have := PIT.Forge.wheelLaw
  exact PIT.Forge.dialLaw

end OAI.NumberTheory.Langlands.LatticeModifications
