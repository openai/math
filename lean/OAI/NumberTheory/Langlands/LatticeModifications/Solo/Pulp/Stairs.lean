module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance

/-!
# Same flare, any activation

Stairs to the loft. A price table at the narrow donor torch,
and a price table at the narrow seat torch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

open XP

variable [VelocityKit.{0}]

namespace Pulp

abbrev Fare := PIT.Qty → ℚ → ℝ

abbrev tariff (P : Pulp W) (rate : Fare) : Fare :=
  fun x y => rate x y / P.vol

/-- Brilliance schema on the narrow lamp, on arrival. -/
structure Stairs (P : Pulp W) (pol : P.act.Polished)
    (g : Face) (o : P.seat.Opals) (a : ℚ) (rate : Fare) : Prop where
  brilliance {I : Type} {U : UFrame I} {d : Deck U} {m w} :
    P.ActDeck g d m w →
    Brilliance (P.glimmer pol o w) U g a m S.clock.totalDim rate

variable [Reamp.{0}]

/-- Brilliance schema on the narrow lamp, at the seat. -/
structure Loft (P : Pulp W) (g : Face) (o : P.seat.Opals) (a : ℚ) (rate : Fare) : Prop where
  brilliance {I : Type} {U : UFrame I} {d : Deck U} {m} :
    P.RankDeck g d m →
    Brilliance (P.seat.lights o I) U g a m S.clock.totalDim rate

/-- Transfer property, also for fronts and plaques with several colors. -/
structure Gust (P : Pulp W) (pol : P.act.Polished) : Prop where
  loft {g o a rate} :
    P.Stairs pol g o a rate → P.Loft g o a (P.tariff rate)
  quoin {g o o' x y z} :
    (∀ {J : Type} {V : UFrame J} {d : Deck V} {m w}, P.ActDeck g d m w →
      Quoin (P.glimmer pol o w) (P.glimmer pol o' w) V g m x y z) →
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {m}, P.RankDeck g d m →
      Quoin (P.seat.lights o I) (P.seat.lights o' I) U g m x y z
  cloven {g o o' o'' x y} :
    (∀ {J : Type} {V : UFrame J} {d : Deck V} {m w}, P.ActDeck g d m w →
      Cloven (P.glimmer pol o w) (P.glimmer pol o' w) (P.glimmer pol o'' w) V g m x y) →
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {m}, P.RankDeck g d m →
      Cloven (P.seat.lights o I) (P.seat.lights o' I) (P.seat.lights o'' I) U g m x y

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
