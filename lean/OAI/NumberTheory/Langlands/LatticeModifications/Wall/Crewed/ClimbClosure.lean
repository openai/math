module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.ClimbProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem climbLaw (S : Shape R) : ClimbLaw S := by
  exact proveClimbLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.climbLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
