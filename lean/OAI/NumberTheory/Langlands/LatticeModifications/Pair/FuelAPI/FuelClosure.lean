module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.FuelAPI
public import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.FuelProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI.PowerClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! # Closure for fuel -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

universe u

public theorem FuelAPI.proved
    (H : Ac.{0}) [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {I : Type} (U : UFrame I) [U.CI] :
    FuelAPI.{u} H U := by
  have := PowerAPI.proved
  have := Price.initialAPI_closed
  have := BUP.law_closed
  exact fuelAPI H U

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
