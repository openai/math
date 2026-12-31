module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond

/-!
# Restricting a bond to a smaller patch

The law applies even to bonds licensed directly by an unrestricted
booking rather than through the crossing clause.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Autumn (W : Palace S) (D : Daylight S) : Prop where
  recrop {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
      {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {d m r C Ω} :
    P.Scene t θ j D → P.Bond t θ j U d m r C → C.Allows Ω →
    P.Bond t θ j U d m (r.crop (some Ω)) (some Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay

