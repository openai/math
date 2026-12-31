module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar

/-! Reactor switch. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false
open Dusk ArithmeticIntersections.Arith FundamentalCurve GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

def On (W : Palace S) [W.Excellent] : Prop :=
  ∀ (T : Tower W.B) [T.Valid] [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]
    (a : Watch W T), a.Stellar → Live a

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
