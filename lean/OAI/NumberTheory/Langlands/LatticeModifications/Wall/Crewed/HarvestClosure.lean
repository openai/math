module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LiftClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinkClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rind
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Swatch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Turbine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Sandbar
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TinyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.RakeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Lather
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete Concrete

variable {R : Roster}

theorem deltaAPI (G : Ground) : DeltaAPI G := by
  exact proveDeltaAPI wash

attribute [local instance] deltaAPI

theorem climateAPI (S : Shape R) : ClimateAPI S := by
  exact proveClimateAPI

attribute [local instance] climateAPI

theorem permitAPI (S : Shape R) : PermitAPI S := by
  exact provePermitAPI AG.ValEnv.extend_algClosed

theorem harvestAPI (S : Shape R) : HarvestAPI S := by
  exact proveHarvestAPI

theorem rind (S : Shape R) : Rind S := by
  exact proveRind

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.deltaAPI Wall.Crewed.climateAPI Wall.Crewed.permitAPI Wall.Crewed.harvestAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
