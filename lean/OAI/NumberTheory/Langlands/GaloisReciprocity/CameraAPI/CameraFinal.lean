module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI.CloseupFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.MatineeAPI.MatineeFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Final theorem for `CameraAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

public theorem CameraAPI.proved : CameraAPI := by
  exact @camera_proof Seat.RawAPI.proved Seat.CloseupAPI.proved
    Arith.EvalRank.proved MatineeAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity
