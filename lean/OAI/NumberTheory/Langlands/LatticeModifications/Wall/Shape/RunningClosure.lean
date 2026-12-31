module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift.RunningProof
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Closure: RunningAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space
open scoped AG.Concrete
variable {R : Roster} (S : Shape R)

open scoped LatticeModifications.Concrete

theorem runningAPI : RunningAPI S := by
  exact Spindrift.law

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
