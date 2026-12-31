module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateJoint
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open scoped AG.Concrete Concrete

attribute [local instance]
  weightAtlasAPI
  bedAPI_closed
  canopyAPI_closed
  J.allValid
  Ground.basisTheorem angleLawTheorem wingIsolationTheorem
  Ground.meadowQPTheorem
  roomLawTheorem
  AG.fiberDimAPI

public theorem rateAPI_closed {R : Roster} (S : Shape R) : S.RateAPI := by
  exact rateJoint S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
