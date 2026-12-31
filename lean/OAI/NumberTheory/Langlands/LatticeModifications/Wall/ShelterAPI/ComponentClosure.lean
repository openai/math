module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Component
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ComponentProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem ShelterAPI.proved {R : Roster} (S : Shape R) : ShelterAPI S := by
  have := landAPI S
  have := AG.chartedAPI R.k
  exact shelterAPI_of_land S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
