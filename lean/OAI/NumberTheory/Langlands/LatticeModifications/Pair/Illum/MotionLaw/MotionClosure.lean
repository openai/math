module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Travel
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.EntryTwilight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.BookClose

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open PIT

attribute [local instance]
  DayLaw.proved Forge.DialLaw.proved Forge.burstLaw
  bareHand openWater keystoneLaw Upper.close haveCastLaw haveCanvasLaw
  clearFilmLaw Lab.BookLaw.proved

public theorem MotionLaw.proved : MotionLaw := by
  have : Test.RFLaw := Test.rfLaw
  obtain ⟨_,_,h⟩ := sail_forth
  exact motionLaw ⟨_,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
