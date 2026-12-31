module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.NozzleProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.RunClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.Well.WellInputs
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure

/-! # Closure: NozzleAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall
open scoped AG.Concrete
variable {R : Roster} [Good (pt R.k)] [ChernAPI R.k] (S : Shape R)

attribute [local instance]
  runAPI
  Ground.meadowQPTheorem
  Ground.basisTheorem
  Well.inputs
  slick

open scoped LatticeModifications.Concrete

theorem nozzleAPI : NozzleAPI S := by
  exact nozzle

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
