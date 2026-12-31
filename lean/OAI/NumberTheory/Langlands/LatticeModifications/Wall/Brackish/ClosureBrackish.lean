module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeBrackish
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure

/-!
# Closure: scoped degree on a mild pixel

A supplement on the calibrated intersection cost for sampling.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

open scoped AG.Concrete Concrete

attribute [local instance]
  Shape.bedAPI_closed
  Shape.canopyAPI_closed
  Ground.basisTheorem
  wingIsolationTheorem
  Ground.meadowQPTheorem
  roomLawTheorem
  rainGuttersClosed
  wetAPI

public theorem brineAPI {R : Roster} (S : Shape R) : BrineAPI S := by
  exact brineJoint S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
