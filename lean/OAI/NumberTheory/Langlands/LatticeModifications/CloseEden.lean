module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
import OAI.NumberTheory.Langlands.LatticeModifications.Ampacity
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon

/-! # Closure obligation (Eden) -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  haveCastLaw haveCanvasLaw
  PIT.openWater PIT.bareHand
  ZenithLaw.proved

theorem haveEdenLaw :
    EdenLaw := by
  exact makeEden

end OAI.NumberTheory.Langlands.LatticeModifications
