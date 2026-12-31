module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Venue
import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Reduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.System
import OAI.NumberTheory.Langlands.PNT.Hecke

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith

attribute [local instance]
  ReversalAPI.proved HaveTiltTrick.proved DeviationAPI.proof HaveTapeSource.proved
  KernelAPI.proved OptimizationAPI.proved Slot.SystemAPI.proved

theorem VenueAPI.proved : VenueAPI := by
  have : PNT.PrimeTheorem := PNT.primeTheorem
  exact UIProof.venueAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity
