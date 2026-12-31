module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CanopyProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open scoped AG.Concrete Concrete

attribute [local instance]
  weightAtlasAPI
  bedAPI_closed

public theorem canopyAPI_closed {R : Roster} (S : Shape R) : S.CanopyAPI := by
  exact canopyAPI S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
