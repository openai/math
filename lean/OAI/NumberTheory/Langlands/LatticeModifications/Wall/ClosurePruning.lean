module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pruning.Pruning
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PruningProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.FiniteRootClosure

/-!
# Closure for Wall pruning geometry
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem pruning (G : Ground) : Pruning G := by
  have := AG.chartDim G.k
  have := AG.ampleAPI
  have := AG.finiteRoot G.k
  exact PruningProof.api G

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
