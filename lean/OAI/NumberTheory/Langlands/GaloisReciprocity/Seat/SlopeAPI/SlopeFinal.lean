module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.Slope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure

/-!
# Final theorem for `SlopeAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

public theorem SlopeAPI.proved : SlopeAPI := by
  exact @slope_proof HaveTapeSource.proved KernelAPI.proved Arith.ChargeTensorAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
