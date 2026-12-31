module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP

/-! Closure: `Ground.meadow_perfectQP`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem Ground.meadow_perfectQP (G : Ground) (ι : Type) [Finite ι] :
    AG.PerfectQP (G.meadow ι) := by
  have := Ground.meadowQPTheorem G
  exact MeadowQP.pqp ι

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
