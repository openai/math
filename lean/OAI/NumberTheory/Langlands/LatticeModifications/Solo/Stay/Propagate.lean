module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RectSolver

/-!
# Propagate the rectangle test

Once we have the bond and it vouches, cofinal appointments give the rectangle
test on every sufficiently high pair via rectangle solver.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Solo.Stay
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Atrise
open Pair.Illum ArithmeticShtukas Choreo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
variable [Stock.StepLaw] [RectSolver]

variable {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (P.seat.script.theme I).Records} {C : Worth.Patch S} {r : (P.role d m).sheets}

theorem Cofi.punch (a : P.Cofi t θ j U m C) (b : P.Bond t θ j U d m r C)
    (v : P.Vouches t θ j U d m r C) (hi : P.playing.W.Inert) :
    Punch (f := P.playing) θ.pair U m r (θ.high j).Wide := by
  intro x y low _ Ω
  obtain ⟨X, Y, above, step⟩ := v.above b a low Ω
  let e : Pair.Echo U P.playing.W := ⟨P.playing.scale, Stock.step U _ _⟩
  exact RectSolver.lower (X := X) (Y := Y) e hi b.ready b.sound b.active low above.le Ω step

variable [SqueezeKS]

theorem cofi_iff {D : Daylight S} [U.CI]
    (hi : P.playing.W.Inert) (p : Procurement W D) (l : P.Loom t θ j U d m)
    (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m) :
    P.Cofi t θ j U m C ↔
      ∃ r, P.Bond t θ j U d m r C ∧
        Punch (f := P.playing) θ.pair U m r (θ.high j).Wide := by
  constructor
  · intro a
    obtain ⟨r, b, voucher⟩ := a.raises v rank l p
    exact ⟨r, b, a.punch b voucher hi⟩
  · rintro ⟨_, b, punch⟩
    exact l.cofi b punch

end Solo.Stay
end OAI.NumberTheory.Langlands.LatticeModifications
