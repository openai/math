module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Link
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Bud
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.BasicClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete

theorem linkAPI (G : Ground) : LinkAPI G := by
  exact proveLinkAPI (fun h g => h.openImm g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.linkAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
