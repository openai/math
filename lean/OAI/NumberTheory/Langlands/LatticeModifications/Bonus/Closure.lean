module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.ShuttleFillerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Bonus law closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

theorem law : Law := by
  have := Shuttle.Filler.wispLaw
  have := DayLaw.proved
  have := haveCastLaw
  have := haveCanvasLaw
  have := PIT.bareHand
  constructor
  intro I K _ T _ P h
  refine P.settlement h ?_
  intro a b e z w r
  exact Shuttle.Filler.WispLaw.grain a b z.prop.usage.toAllowed (w ▸ z.prop.width) r e

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

