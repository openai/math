module
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Closure
import OAI.NumberTheory.Langlands.Low.SpiresClosure
import OAI.ArithmeticGeometry.Langlands.BrewProof

/-! # Tape jobs from a perennial ecology

Invoke for example with `Day.ecology` (`Day.AtriumDay`) and
`Day.perennial` (`Day.Perennial`).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [Wires.ExtensionKit.{0,0}]

theorem Atrium.Ecology.gains {c : Census} {W : Palace S} [W.Prepared]
    (h : W.Ecology c) (hd : 0 < S.clock.totalDim)
    (per : ∀ ⦃p⦄ (l : S.Scope p), (c.emblem l).Perennial)
    (p) (hp : S.Strong p) (e) (l) :
    (h.warranty p hp e l).tape.Packed (V := (W.act p e).singer)
      (W.fleet p) (c.emblem l) (W.frost c).suit := by
  let := brew_proof
  let := Low.churchAPI
  let := Lander.landerKit
  have w := h.warranty p hp e l
  exact Lander.LanderKit.pack
    ⟨w.stock (W.brightAll p e), w.civil, w.clear⟩ hd (per l) (h.winter p hp l)

end OAI.NumberTheory.Langlands.LatticeModifications
