module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BeltProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClimeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureArm

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open scoped AG.Concrete Concrete

attribute [local instance]
  bedAPI_closed
  rateAPI_closed
  armAPI

public theorem hingeAPI_closed {R : Roster} (S : Shape R) : S.HingeAPI := by
  exact hingeAPI arborLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
