module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.RoomBasis
import OAI.NumberTheory.Langlands.AG.AmpleClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

public theorem meadowQPTheorem (G : Ground) : MeadowQP G := by
  have := AG.ampleAPI
  exact G.meadowQP

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
