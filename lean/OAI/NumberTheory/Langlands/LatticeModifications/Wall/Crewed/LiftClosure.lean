module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Job
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Lather
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete

theorem liftAPI (G : Ground) : LiftAPI G := by
  exact proveLiftAPI wash

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.liftAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
