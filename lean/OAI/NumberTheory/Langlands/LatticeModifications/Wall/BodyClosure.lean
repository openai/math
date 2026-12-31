module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ascend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Cellary
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped AG.Concrete Concrete
attribute [local instance] landAPI crownAPI ascendAPI

theorem bodyAPI (R : Roster) : BodyAPI R := by
  exact ⟨fun S => Ordnance.eventually_body (Crewed.rind S)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.bodyAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
