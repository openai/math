module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Squeeze

/-!
# Purchasing a local mask bond

Signature. This buys:
* the mirrored curtain, with stationary booking;
* the bond, given local painting of each mirror mask.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Procurement (W : Palace S) (D : Daylight S) : Prop where
  mirror {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
    {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} [U.CI] {d : Deck U} {m} :
    P.Scene t θ j D → (P.pulp t).RankDeck θ.pair.face d m →
    ∃ y s, P.Curtain t θ j U d m y s
  issue {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
    {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {d m y s}
    (h : P.Curtain t θ j U d m y s)
    {C : Worth.Patch S} :
    (∀ Ω, C.Allows Ω → ∀ q, (θ.high j).Wide q → KSAll h.plug s Ω q) →
    ∃ r, P.Bond t θ j U d m r C ∧ Cross h.plug (θ.high j).Wide r (s.crop C)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
