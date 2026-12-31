module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Natural
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.SlopeFinal

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

theorem DeficitAPI.proved : DeficitAPI := by
  exact @Pure.basic SlopeAPI.proved HaveTapeRank.proved RawAPI.proved

theorem ResponseAPI.proved : ResponseAPI := by
  exact @Pure.full SlopeAPI.proved HaveTapeRank.proved RawAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
