module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SilkTriangular

/-! Closure of Button API. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem buttonAPI : ButtonAPI := by
  have := Sampling.triangularLaw
  exact ButtonProof.buttons

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
