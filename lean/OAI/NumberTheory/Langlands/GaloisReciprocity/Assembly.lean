module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.InverseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseAge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Efficiency
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.GaloisReciprocity.EchoLock
import OAI.NumberTheory.Langlands.GaloisReciprocity.Sidelight
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Bass
import OAI.NumberTheory.Langlands.GaloisReciprocity.Resin
import OAI.NumberTheory.Langlands.GaloisReciprocity.League.Register
import OAI.NumberTheory.Langlands.GaloisReciprocity.RideProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.StudioProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.FitProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup.HarmonicsProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Steady
import OAI.NumberTheory.Langlands.GaloisReciprocity.ConcertProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.PassProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# StationAPI assembly

`stationAPI` collects external API
assumptions; activation goes in `StationAPI.StationClosure`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve
open ArithmeticIntersections Packet Arith RoundTrip

theorem stationAPI
    [PNT.PrimeTheorem]
    [HaveCanSpec] [HaveTiltTrick] [Arith.ReversalAPI] [EvalRank]
    [GoodModelAPI] [LimitSpecAPI] [Base.HaveRelay] [Base.HaveScaled]
    [ETape.DepthAPI] [ETape.RankAPI] [ETape.AgeAPI] [ETape.ReversalAPI]
    [HaveReversePlaces] [Fuse.EfficiencyAPI] [ETape.SlotRichAPI]
    [Slot.SystemAPI] [VenueAPI] :
    StationAPI := by
  let : Heating := {
    toFitKit := FitKit.proved
    reach := fun _ => ⟨ETape.AgeAPI.age⟩
    excess := fun _ => inferInstance }
  let := ETape.TransportAPI.proved
  let := Blend.PassAPI.proved
  let := RideAPI.proof
  let := AgeAPI.proof
  let := AcousticAPI.proved
  let := Boost.proof
  let := Mixup.harmonicsAPI
  constructor
  intro B _ t L wide seed
  have hL : t.L ≤ L := by linarith [t.L_pos]
  obtain ⟨f, s, air, host⟩ := League.register (fun _ => Studio.proof hL) B wide seed
  have reach : ∀ v : Venue f, AgeReach v.B.P := fun v => Heating.reach v.B
  have reg : s.campus.Regular := by
    refine s.regular fun K => ?_
    obtain ⟨v, _, b, h, _⟩ := Broadcast.exists_firm K
    obtain ⟨X, _⟩ := frame_of_mass hL zero_lt_one
    exact b.rich h X
  refine ⟨s.campus, ?_, host, air.theater reach⟩
  exact {
    toRegular := reg
    fusion := air.fusion reach
    saturation := tour hL t.horizon air reg
    terminal := air.terminal
    inset := air.inset reg }

end OAI.NumberTheory.Langlands.GaloisReciprocity
