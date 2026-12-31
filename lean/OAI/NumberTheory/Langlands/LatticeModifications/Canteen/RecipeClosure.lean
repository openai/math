module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.RecipeLaw.Recipe
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Drift
import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Scatter
import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.RunClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.NozzleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.Well.WellInputs
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartProof

/-! # Closure: RecipeLaw -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open AG Space Wall
open scoped AG.Concrete
variable {R : Roster} [Good (pt R.k)] (S : Shape R)

attribute [local instance]
  Lintel.harvestAPI
  Lintel.nozzleAPI
  Lintel.runAPI
  scatter
  matchLaw
  wingIsolationTheorem
  roomLawTheorem
  Ground.meadowQPTheorem
  Ground.basisTheorem
  slick
  openSurjAPI
  angleLawTheorem
  Well.inputs
  plumbLaw

open scoped LatticeModifications.Concrete
attribute [local instance_reducible] Roster.duo

theorem recipeLaw : RecipeLaw S := by
  exact recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
