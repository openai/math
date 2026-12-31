module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Assembly
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.Base.HaveRelay
import OAI.NumberTheory.Langlands.Base.HaveScaled
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Efficiency
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.System
import OAI.NumberTheory.Langlands.GaloisReciprocity.VenueAPI.UIClosure

/-!
# Station API

Activation.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

open ArithmeticIntersections Arith

public theorem StationAPI.proved : StationAPI := by
  have := PNT.primeTheorem
  have := HaveCanSpec.proved
  have := HaveTiltTrick.proved
  have := Arith.ReversalAPI.proved
  have := EvalRank.proved
  have := GoodModelAPI.proved
  have := LimitSpecAPI.proved
  have := Base.haveRelay
  have := Base.haveScaled
  have := HaveReversePlaces.proved
  have := Fuse.EfficiencyAPI.proved
  have := ETape.slotRichAPI
  have := Slot.SystemAPI.proved
  have := VenueAPI.proved
  exact stationAPI

end OAI.NumberTheory.Langlands.GaloisReciprocity
