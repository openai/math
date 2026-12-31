module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuditoriumAPI.Auditorium
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningMake
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Listening

/-! Closure: `auditoriumAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem auditoriumAPI (R : Roster) : AuditoriumAPI R := by
  let := lining R
  exact listening R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
