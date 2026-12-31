module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clime
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.ClimeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped AG.Concrete Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem climeAPI (S : Shape R) : ClimeAPI S := by
  exact Crewed.proveClimeAPI AG.GD.Tiled.port_eq_top

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.climeAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
