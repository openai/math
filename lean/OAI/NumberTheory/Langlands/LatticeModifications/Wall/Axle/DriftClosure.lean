module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.DriftProof

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

public theorem driftLaw {R : Roster} (S : Shape R) : DriftLaw S := by
  exact drift S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
