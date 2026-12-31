module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAssemble
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

public theorem SocketAPI.proved : SocketAPI := by
  have := Seat.RawAPI.proved
  apply socketAPI_of_weaves
  have := Arith.ChargeTensorAPI.proved
  intro R _ _ _ r X _ A B p x
  exact r.d_weave X p x

end OAI.NumberTheory.Langlands.GaloisReciprocity
