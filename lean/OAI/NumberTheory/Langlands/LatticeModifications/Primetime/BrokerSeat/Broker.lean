module

public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Jets
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume

/-!
# Broker

High aperture two-slot appointment at the stationary booking.
`BrokerSeat` is the predicate saying we can issue PairTreaty there
under pulse assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

open ArithmeticIntersections Arith Wall Solo Supply ArithmeticShtukas Choreo
open scoped Flume

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Flume]

def BrokerSeat (W : Palace S) (ρ : Reservoir) (D : Daylight S) : Prop :=
  ∀ (P : Stay W)
    (g : Rise P.l Unit)
    (t : Terrain P.l (fun _ => g.y ()))
    (θ : Tune P.l (g.y ()))
    (p : Zither.Plans g t θ)
    (v : Bool → S.FanMap)
    (o : Bool → P.seat.Opals),
  P.Scene t θ p.j D →
  p.Harmonious D ρ →
  p.salon.flare.Jets →
  (∀ i, (P.pulp t).Punch D ρ p.pantry p.K (p.P.side i) (p.P.s.slot i) (v i) (o i)) →
  ∀ {I : Type} {U : UFrame I} {d m r},
    P.Booked t θ p.j U d m r →
    Lease.PairTreaty (p.harp.zoom v) r (fun i => P.seat.lights (o i) I) ((P.vol ^ 2)⁻¹)

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
