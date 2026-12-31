module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TinyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Scaffold.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VerifyClosed
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! # Loom generation closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall
variable {R : Roster}

public theorem loomAPI (S : Shape R) : LoomAPI S := by
  open scoped AG.Concrete in
  have := AG.chartDim R.k
  have := Inspection.verifyAPI R.k
  exact Farm.Beat.Scaffold.weaving

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
