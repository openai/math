module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Evenfall
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden

/-! # Closure obligation (Evening) -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Lab.BookLaw.proved haveCanvasLaw haveCastLaw ZenithLaw.proved haveEdenLaw

theorem haveEveningLaw :
    EveningLaw := by
  exact eveningLaw

end OAI.NumberTheory.Langlands.LatticeModifications
