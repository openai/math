module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Interlock

/-! # Closure: Sage exchange -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem sageExchange (R : Roster) : SageExchange R := by
  constructor
  intro S r i a h X G l l' f f' F F' e p
  exact p.oil (fun k k' => Shape.Rattle.balm h k k')

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
