module

public import OAI.NumberTheory.Langlands.LatticeModifications.Carousel.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark

/-!
# Playing a point at a yaw
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply KH Solo Filter
open scoped _root_.Topology

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}


namespace Solo.Seat
open PIT

variable {I : Type} {U : UFrame I} (seat : Seat W) (g : Face) (d : Deck U)
  (m : (seat.script.theme I).Records)

/-- Marker unit per ribbon. -/
def rate (A : I → Tokens) (n : I → Marker) (i : I) : ℝ :=
  (m.station U g).unit n i / (W.bg.fuel S).ribbon (glyph d A i)

/-- Paid credentials at one width, yaw and deck. -/
structure Played (x : Qty) (b : ℚ) (o : seat.Opals) : Prop where
  sq : Squeeze (Podium.stand 0 m U g) x x
    (XP.brow (seat.lights o I) m b) (XP.brow (seat.lights o I) m b)
  equals : ∀ A n, Tier d g 3 x A n →
    Tendsto (fun i =>
      plateQuote (Podium.stand 0 m U g) ⊤ (XP.brow (seat.lights o I) m b) A n i -
      rk (o b (glyph d A i)) / seat.rate g d m A n i) U.f (𝓝 0)

end Solo.Seat
end OAI.NumberTheory.Langlands.LatticeModifications
