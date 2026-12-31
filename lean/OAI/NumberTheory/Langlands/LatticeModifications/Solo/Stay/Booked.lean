module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.SoloBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Ribbon

/-!
# Booked stationary appointment

Weather viability provided separately by Scene. Here a booked score
requires high fees, not necessarily low; in particular it doesn't
prescribe readings on a dyad or compatibility with other appointments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Choreo Gig

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} (P : Solo.Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ) {I : Type} (U : UFrame I)

structure Booked (d : Deck U) (m) (r : (P.role d m).sheets) : Prop where
  rank : (P.pulp t).RankDeck θ.pair.face d m
  ci : U.CI
  claim : (P.role d m).claimHigh (P.office t U) θ j (P.fee t θ j) r

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
