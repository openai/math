module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.ReadsTatted.Token

/-!
# A stationary pass

The Era seat can issue a high Booked receipt at every buyer deck,
with tatted readings (as for a single donor). At one appearance;
not asking to transfer the same booking across donors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}
variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable (P : Solo.Stay W) (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ)

def Pass :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {d : Deck U} {m},
    (P.pulp t).RankDeck θ.pair.face d m →
    (∃ r, P.Booked t θ j U d m r) ∧
      ((P.role d m).series θ.pair).ReadsTatted
        ((P.office t U).meeting θ j) (θ.high j).Wide

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
