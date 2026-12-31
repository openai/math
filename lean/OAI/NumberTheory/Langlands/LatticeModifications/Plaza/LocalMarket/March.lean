module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vacancy
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Decoder
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Dawn

/-!
# Hero mechanism

At a serving station, Vacancy gives a cleared pulse on either side;
so even without the client's marker at hand, we can obtain
`TradesAt`, which gives the availability and pairing guarantees.
For the formula itself, switch the mask orientation for LocalMarket.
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
variable [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]

theorem LocalMarket.hero {j : Census} (m : LocalMarket W r D) (port : Solo.Port W D r j) :
    Hero W r D := by
  intro I U H C c serve up
  have y := serve.toSite.vacancy port false
  obtain ⟨q, clear⟩ := serve.toSite.vacancy port true
  have t := m.trades serve up clear y
  refine {
    spool := t.spool
    x := t.x
    y := t.y
    plays := t.plays
    accounts := fun u x => (t.plays u x).accounts
    canX := t.canX
    canY := t.canY
    attractive := fun {_} x {_ _} c w => m.attractive (x := x) serve.toSite c w
    honours := ?_ }
  intro loc e u x p ψ χ clear maker lit fee fee' Ω L reader yes E ae
  have t' := m.trades serve up clear y
  have litcopy := lit
  obtain ⟨_, _, _, real, imag⟩ := litcopy
  have reads := reader.reads (m.uniform serve up clear y u real.range.1 imag.range.1 fee fee')
  exact rebill H.P.l ae (t'.exchange u x H.factor_pos.ne' maker lit fee fee' reads yes).2

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
