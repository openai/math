module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stencil

/-!
# Authenticity test on an active pair

At two Pearl appointments one may have other wires identified with
the explicit ambient wires. The identifications can be active ones;
the resulting two-wire kernel may therefore be given to us initially
only as active. We still want to test authenticity by `Accrues`, and
to know that it will agree exactly with our passive kernel if issued.
Here is the test, without reference to the identifications.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Medial

open Pair Pair.Illum Solo Solo.Stay
open ArithmeticIntersections Arith Emission Stereo ArithmeticShtukas Choreo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable (P : Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ)
  {I : Type} {U : UFrame I} {d : Supply.Deck U}
  {m : (P.seat.script.theme I).Records}
  (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx)
  (y : Pearl P.playing U m θ.pair.fy)

/-- `Stencil` test for an active kernel. -/
def PairTest (Ω : Worth.Mask S) (K : Sb (P.playing.see U (skin x y))) : Prop :=
  P.Accrues t θ j U m (gem h x y).toBuoy Ω ((nest h x y).push K)

namespace PairTest

variable {P t θ j h x y} {Ω : Worth.Mask S}

theorem receipt {K} (test : PairTest P t θ j h x y Ω K)
    (pay : ∀ b, K = (P.playing.see U).sub b → stepBank U _ b 0) :
    P.Receipt t θ j U m h Ω x y := by
  refine ⟨lace h x y, (nest h x y).push K, ?_, test⟩
  have e := (nest_iso h x y).monic.pull_push K
  erw [nest, Mor.seq_pull] at e
  exact fun b eb => pay b (eb.trans e).symm

variable {C : Worth.Patch S} {r : (P.role d m).sheets}

theorem iff_seen (v : P.Vouches t θ j U d m r C)
    (high : (θ.high j).Wide (x.fare + y.fare))
    {b} (witness : P.Stencil t θ j U m h x y (C.crop Ω) b) (K) :
    PairTest P t θ j h x y (C.crop Ω) K ↔ K = (P.playing.see U).sub b := by
  refine ⟨fun test => ?_, fun e => e.symm ▸ witness⟩
  apply (nest_iso h x y).monic.push_injective
  exact ((v (gem h x y) high Ω _).mp test).trans
    ((v (gem h x y) high Ω _).mp witness).symm

end PairTest
end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Medial
