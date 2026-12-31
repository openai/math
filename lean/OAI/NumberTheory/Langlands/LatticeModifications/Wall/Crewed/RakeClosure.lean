module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rake
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Hoe
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Lather

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete

theorem rakeAPI (G : Ground) : RakeAPI G := by
  exact proveRakeAPI wash

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.rakeAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
