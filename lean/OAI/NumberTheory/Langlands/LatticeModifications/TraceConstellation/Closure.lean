module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.API
import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.BuoyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.HeartClosure

/-! # Constellations -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union Supply PIT Emission Oriel ArithmeticIntersections Arith Solo Moray Wall Filigree KH

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}]
  {P : Pulp W} {I : Type} {s : Foyer P I}

theorem constellation (lit : ∃ b, s.Beacon b) (c : Seal.Mode) :
    Constellation s c := by
  let := EyeYear.atlas
  let := Stern.buoyAPI
  let := snapLaw
  exact assembly c lit Stern.commonHearts

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
