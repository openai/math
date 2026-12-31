module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateProof

/-! Estate tilings. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open scoped AG.Concrete

theorem estateAPI (G : Ground) : EstateAPI G := by
  exact proveEstateAPI G

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Bunker.estateAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
