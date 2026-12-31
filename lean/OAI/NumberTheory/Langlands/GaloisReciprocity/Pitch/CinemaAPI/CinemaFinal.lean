module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI.CloseupFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.MatineeAPI.MatineeFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI.PeelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
# Final theorem for `CinemaAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

public theorem CinemaAPI.proved : CinemaAPI := by
  exact @CinemaAPI.of_lens MatineeAPI.proved Arith.EvalRank.proved
    Arith.SpCylAPI.proved Seat.RawAPI.proved Seat.CloseupAPI.proved
    Seat.PeelAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
