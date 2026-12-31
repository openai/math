module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborKite
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.Glide

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG
open scoped Concrete

variable {R : Roster} (S : Shape R)

theorem kiteAPI_closed : S.KiteAPI := by
  exact kiteAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Shape.kiteAPI_closed
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
