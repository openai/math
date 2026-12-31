module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Marketplace.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local

/-!
# Global Market

Open stations are global cases of LocalMarket.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]
variable [Db.Law]

variable {D : Daylight S} {r : Wall.Reservoir}

theorem LocalMarket.marketplace (m : LocalMarket W r D) :
    Marketplace W r D where
  loft o c := m.loft o.toSite c
  trades o up c y := by
    have t := m.trades o.serves up c y
    refine {
      spool := t.spool
      x := t.x
      y := t.y
      plays := t.plays
      canX := t.canX
      canY := t.canY
      exchange := ?_ }
    intro e u x v χ ψ hv maker lit fee fee' Ω L reads _
    exact t.exchange u x hv maker lit fee fee' reads rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
