module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BonfireClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall

theorem flameAPI (R : Roster) : FlameAPI R := by
  have := bonfireAPI R
  exact flame_of_bonfire R

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
