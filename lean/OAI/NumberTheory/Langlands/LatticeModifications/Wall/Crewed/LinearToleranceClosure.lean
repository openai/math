module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LinearTolerance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.ToleranceProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.TubeClosure.TubeCriterion

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem linearToleranceLaw (S : Shape R) : LinearToleranceLaw S := by
  exact proveLinearToleranceLaw AG.TubeClosure.criterion

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.linearToleranceLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
