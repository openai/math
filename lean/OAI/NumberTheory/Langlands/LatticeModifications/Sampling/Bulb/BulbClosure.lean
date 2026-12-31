module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Calibrate
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.FiniteRootClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-!
# Sampling closure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open scoped AG.Concrete

theorem api (G : Wall.Ground) [AG.Good (AG.Space.pt G.k)] : API G := by
  have := AG.chowField G.k G.p
  have := AG.ampleAPI
  have := AG.finiteRoot G.k
  have : Kit G.k := by constructor <;> infer_instance
  exact bulbAPI G

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
