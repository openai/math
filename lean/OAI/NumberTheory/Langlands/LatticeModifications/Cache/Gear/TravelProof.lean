module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TravelLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.RoadLaw

/-! # Travel from tickets and geometry -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
variable {H : h.Listed p s σ r} {H' : h'.Listed q s σ r'} {Ω : M}
variable {l : Aglet I} {l' : Aglet J}
variable {A : Arrows h h'} {back : Prop}

theorem Road.ride (d : Road A back) (t : Tickets H H' Ω A back) :
    Ride H H' Ω A back :=
  ⟨t,d.X,d.Y,d.Z,d.commute⟩

variable [JourneyLaw] [StationLaw]
variable [MicLaw] [DaylightLaw] [TicketLaw]
variable [SaddleLaw]

theorem Road.returns [RoofLaw] (d : Road A back) (t : Tickets H H' Ω A back) (g : back) :
    Return H H' Ω A :=
  let ⟨_,_,_⟩ := d.iso g
  (d.ride t).returnTrip g

omit [Serre.Available] in
theorem travelLaw [RoadLaw] : TravelLaw where
  moon := seek
  park := park
  fly H H' f Ω := ((RoadLaw.fly H H' f).ride (TicketLaw.fly H H' f Ω)).wayfare
  board H H' b Ω := ((RoadLaw.board H H' b).ride (TicketLaw.board H H' b Ω)).wayfare
  back H H' b Ω := (RoadLaw.board H H' b).returns (TicketLaw.board H H' b Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
