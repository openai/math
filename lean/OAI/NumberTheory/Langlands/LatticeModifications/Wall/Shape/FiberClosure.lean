module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakGeo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborMeadow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PolishPayload

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space
open scoped AG.Concrete
open scoped LatticeModifications.Concrete

variable {R : Roster} (S : Shape R)

theorem peakGeoAPI_closed : S.PeakGeoAPI := by
  exact peakGeoAPI

theorem peakPayloadAPI_closed [Good (pt R.k)] : S.PeakPayloadAPI := by
  exact peakPayloadAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Shape.peakGeoAPI_closed
  Wall.Shape.peakPayloadAPI_closed
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
