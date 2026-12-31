module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Rainbow
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond

/-! The Era bonfire. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open ArithmeticIntersections Arith ArithmeticShtukas Choreo PIT Supply Cuisine Solo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} {D : Daylight S}

def OvenPress (W : Palace S) (D : Daylight S) : Prop :=
  ∀ {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {g : Tune P.l a}
    {I : Type} {U : UFrame I} {b m r} {C : Worth.Patch S},
    P.Scene t g 1 D →
    P.Bond t g 1 U b m r C →
    Rainbow t g →
    Bonfire (m.station U g.pair.face) r (g.high 1) C.area (S.clock.kappa P.offset g.w)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
