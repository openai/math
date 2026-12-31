module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Run
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.RunProof
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.SlickProof

/-! # Closure: RunAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall
open scoped AG.Concrete
variable {R : Roster} [Good (pt R.k)] (S : Shape R)

attribute [local instance]
  Ground.meadowQPTheorem
  angleLawTheorem
  slick

open scoped LatticeModifications.Concrete

theorem runAPI : RunAPI S := by
  exact run

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
