module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Buying horizontal receipts

Given cofinal appointments, one can purchase a local bond
with punch — that is, enter the illumination engine with
the masks for this patch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Atrise
open Pair.Illum ArithmeticShtukas Choreo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

structure Mast (W : Palace S) (D : Daylight S) : Prop where
  cofi_iff {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
      {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} [U.CI]
      {d : Deck U} {m} {C : Worth.Patch S} :
    P.Scene t θ j D → P.seat.sys.Attained →
    (P.pulp t).RankDeck θ.pair.face d m →
      (P.Cofi t θ j U m C ↔
       ∃ r, P.Bond t θ j U d m r C ∧
        Punch (f := P.playing) θ.pair U m r (θ.high j).Wide)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
