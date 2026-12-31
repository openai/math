module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank

/-!
# Closure: peel calculus
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI

open ArithmeticIntersections Arith

public theorem proved : PeelAPI := by
  have := HaveTapeRank.proved
  have := EvalRank.proved
  have := SpCylAPI.proved
  have := RedSpTensor.proved
  exact provePeel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
