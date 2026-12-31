module
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer.Valid.AquiferFill
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureArm
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Belt

/-! Reservoir closure at canonical Flume. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir

open scoped AG.Concrete Concrete

attribute [local instance] armAPI plateauAPI

public theorem wellspring_neBot : wellspring.full.NeBot := by
  apply Aquifer.Valid.neBot
  apply wellspring_valid
  exact Shape.hingeAPI_closed

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
