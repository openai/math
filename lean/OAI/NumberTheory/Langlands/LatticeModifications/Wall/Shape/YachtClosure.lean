module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PierClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarborClosure
import OAI.NumberTheory.Langlands.AG.Concrete.WPChowClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RunningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtResult

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space
open scoped AG.Concrete
open scoped LatticeModifications.Concrete

attribute [local instance] runningAPI

variable {R : Roster} (S : Shape R)

theorem yachtAPI_closed [Good (pt R.k)] : S.YachtAPI := by
  exact yachtAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Shape.yachtAPI_closed
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
