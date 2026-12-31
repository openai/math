module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise

/-!
# Stitching two deck earns

When the supply records associated to one rank deck extend to
another ("Rise"), the two bookings through
that station's kernel appointment compare, **even for patch licenses**.
This includes availability in both directions, with no need to simply
assume a purchase there too.

No claims here about rectangular approximation or axis-paid movement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay

open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Hem {W : Palace S} (P : Solo.Stay W) {a : S.QuakeShape}
    (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ) {I : Type}
    (U : UFrame I) (d : Deck U) (m : (P.seat.script.theme I).Records)
    (d' : Deck U) (n : (P.seat.script.theme I).Records) : Prop where
  reuse {C : Worth.Patch S} :
    (∃ r, P.Bond t θ j U d m r C) ↔ (∃ r, P.Bond t θ j U d' n r C)
  cross {C : Worth.Patch S} {r s} :
    P.Bond t θ j U d m r C → P.Bond t θ j U d' n s C →
    RiseCross (P.seat.years I) θ.pair.face m n (θ.high j).Wide r s

structure Stitchback (W : Palace S) (D : Daylight S) : Prop where
  hem {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
    {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {d m d' n} :
    P.Scene t θ j D →
    (P.pulp t).RankDeck θ.pair.face d m → (P.pulp t).RankDeck θ.pair.face d' n →
    Rise U θ.pair.face m θ.pair.face n →
    P.Hem t θ j U d m d' n

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
