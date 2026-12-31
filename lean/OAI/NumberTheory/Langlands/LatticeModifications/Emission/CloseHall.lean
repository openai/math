module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.HallGreen
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! # Closure obligation (Hall) -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

attribute [local instance]
  ZenithLaw.proved haveCastLaw haveCanvasLaw

theorem haveHallLaw :
    HallLaw := by
  exact hallLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
