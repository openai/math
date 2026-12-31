module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plumbing
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb

/-! Closure: `plumbing`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem plumbing (R : Roster) : Plumbing R := by
  have := AG.chartedAPI R.k
  exact plumb R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
