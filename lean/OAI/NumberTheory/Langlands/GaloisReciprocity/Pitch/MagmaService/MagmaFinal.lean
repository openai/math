module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MagmaService
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI.CinemaFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI.CloseupFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MagmaFeed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryFinal

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

theorem MagmaService.proved : MagmaService := by
  let := Arith.HaveTiltTrick.proved
  let := haveScene
  let := Seat.RawAPI.proved
  let := Seat.CloseupAPI.proved
  let := CinemaAPI.proved
  let := weatherProof
  exact feed ovenBake

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
