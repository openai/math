module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Harvest
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.HarvestProof
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.Cup.Closure

/-! # Closure: HarvestAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall
open scoped AG.Concrete
variable {R : Roster} [Good (pt R.k)] [ChernAPI R.k] (S : Shape R)

attribute [local instance]
  wingIsolationTheorem
  roomLawTheorem
  Ground.meadowQPTheorem
  angleLawTheorem

open scoped LatticeModifications.Concrete

theorem harvestAPI : HarvestAPI S := by
  exact harvest S

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
