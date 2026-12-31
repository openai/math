module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.BatanLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space
open scoped AG.Concrete
open scoped LatticeModifications.Concrete

variable {R : Roster} (S : Shape R)

theorem batanLaw_closed [Good (pt R.k)] [ChernAPI R.k] : S.BatanLaw := by
  exact batanLaw S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Shape.batanLaw_closed
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
