module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer

/-!
# Final theorem for `RawAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

public theorem RawAPI.proved : RawAPI := by
  exact @raw_proof Arith.EvalRank.proved Arith.SpCylAPI.proved
    Arith.ChargeTensorAPI.proved HaveTapeRank.proved
    HaveTapeTransfer.proved HaveTapeRow.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
