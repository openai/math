module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.FiniteRootClosure

/-!
# Closure for Spray
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

theorem sprayAPI (G : Wall.Ground) : SprayAPI G := by
  have := AG.chartDim G.k
  have := AG.finiteRoot G.k
  exact SprayProof.api G

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
