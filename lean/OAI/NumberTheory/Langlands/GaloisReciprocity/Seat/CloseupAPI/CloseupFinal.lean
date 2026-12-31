module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI.PeelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Final theorem for `CloseupAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

public theorem CloseupAPI.proved : CloseupAPI := by
  exact @closeup_proof RawAPI.proved PeelAPI.proved Arith.EvalRank.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
