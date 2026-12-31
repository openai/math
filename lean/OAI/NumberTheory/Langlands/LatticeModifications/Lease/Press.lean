module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hut

/-!
# The press

Upper syntax for the Lease return solver.

At a booked year of a Gig appointment we want:
* arbitrary bare payloads (see `Passenger`, `Holds`);
* a compatible pair treaty.

For both, have it suffice to test the corresponding predicate at
episodes, even just canonical years there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open ArithmeticIntersections Arith ArithmeticShtukas Choreo Supply Emission Filter
open Cuisine Primetime Stereo Solo
open Rush Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [VelocityKit.{0}]
variable [Reamp.{0}] [Serre.Available.{0}]

variable (P : Stay W) {a : S.QuakeShape}
variable (t : Terrain P.l (fun _ => a)) (θ : Tune P.l a) (j : ℚ)
variable (pol : P.act.Polished)

abbrev shade : Shade P pol := (Gig.hut W P.l pol).still

variable (D : Daylight S)
local notation "yrs" => P.seat.years
local notation "k" => shade P pol

def Return : Prop :=
  ∀ R : Passenger W.bg.N.op (Plaque S),
    Holds (θ.high j) R →
    AtPeak P t θ j pol k D R →
    ∀ {I : Type} {U : UFrame I} {d m r}, P.Booked t θ j U d m r →
      R (yrs I) U m r

abbrev Beacon := Signal P t θ j pol k D

structure Press (W : Palace S) (D : Daylight S) : Prop where
  returns {P : Stay W} {a} {t : Terrain P.l (fun _ => a)} {θ j pol} :
    P.Scene t θ j D → Return P t θ j pol D
  quarter {P : Stay W} {a} {t : Terrain P.l (fun _ => a)} {θ j pol o z} :
    P.Scene t θ j D →
    Agreement P t θ j pol o z →
    Beacon P t θ j pol D o z →
    ∀ {I : Type} {U : UFrame I} {d m r}, P.Booked t θ j U d m r →
      PairTreaty z r (fun i => P.seat.lights (o i) I) ((P.vol^2)⁻¹)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
