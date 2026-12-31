module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ward
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.WardProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem wardLaw (S : Shape R) : WardLaw S := by
  exact proveWardLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.wardLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
