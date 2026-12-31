module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WireLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WireBuild
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-!
# Closures for bare widening
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

theorem spanLaw : SpanLaw := by
  exact @spanBuild haveCanvasLaw haveCastLaw
    (@Test.rfLaw (@CanvasLaw.pricing haveCanvasLaw)) DayLaw.proved PIT.Forge.DialLaw.proved

theorem wireLaw : WireLaw := by
  exact @wireBuild haveCanvasLaw haveCastLaw
    (@Test.rfLaw (@CanvasLaw.pricing haveCanvasLaw)) DayLaw.proved PIT.Forge.DialLaw.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
