module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine

/-!
# From width to rank, at a dial setting

Like solo loft, with variable dial, fee at endpoint,
pledge at sub-apertures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Podium

open ArithmeticIntersections Arith Supply Emission Couture Filter Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

def Low (P : Pulp W) (pol : P.act.Polished) (κ : ℕ)
    (g : Face) (o : P.seat.Opals) (a : ℚ) (rate : Pulp.Fare) :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {m w},
    P.ActDeck g d m w →
      Shine κ (P.glimmer pol o w) U g a m S.clock.totalDim rate

def High (P : Pulp W) (κ : ℕ)
    (g : Face) (o : P.seat.Opals) (a : ℚ) (rate : Pulp.Fare) :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {m},
    P.RankDeck g d m →
      Shine κ (P.seat.lights o I) U g a m S.clock.totalDim rate

def Core (W : Palace S) :=
  ∀ {P : Pulp W} {pol κ g o a rate},
    P.Duty pol → Low P pol κ g o a rate →
    High P κ g o a (P.tariff rate)

end OAI.NumberTheory.Langlands.LatticeModifications.Podium
