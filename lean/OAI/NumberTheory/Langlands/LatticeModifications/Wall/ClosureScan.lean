module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureRainy

/-! Closure: `scanAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem scanAPI (R : Roster) : ScanAPI R := by
  have := wetAPI R
  have := rainy R
  exact scanAPI_of_rainy R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
