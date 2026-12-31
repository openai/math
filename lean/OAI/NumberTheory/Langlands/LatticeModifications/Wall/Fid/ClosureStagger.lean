module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.HingeStagger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Stable.Invariance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.InvarianceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.StaggerProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateJoint
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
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
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open Shape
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
  rateAPI_closed

public theorem stagger_closed {R : Roster} (S : Shape R) :
    Stagger S ∧ Stable S := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : S.Canvas := canvas
  have : Reading.Steam R.k := Reading.steam
  have : AG.Slick R.k := AG.slick _
  have : LensDimAPI R.k := lensDimProof
  exact ⟨stagger, stable⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
