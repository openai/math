module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Table
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Unary credentials at any cleared pulse

Here we package together the Wallet, Backed and Table premises.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open ArithmeticIntersections Arith Supply Solo Inspector Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Reamp.{0}] [Serre.Available.{0}]
    {W : Palace S} {I : Type} {U : UFrame I}
    (H : Plaza.Station W U) (b : Bool) (q : H.Pulse)

abbrev face := (H.θ.site H.t).side b

abbrev lights := H.P.seat.lights q.o I

structure Paid : Prop where
  wallet : H.p.Wallet U H.recd (face H b) q.o H.a
  backed : (lights H q).Backed U (face H b) H.a H.recd
    (H.P.seat.dials I) (fun _ => S.clock.totalDim)
  table : EyeYear.Table (lights H q) U (face H b) H.a H.recd

variable [VelocityKit.{0}] {D : Daylight S} {r : Wall.Reservoir}

open Moray Wall Filigree

theorem paid [W.Equipped] [W.Installed]
    [Solo.Desk W] [Gusts W] [Lander.PrintedKit] [EyeYear.Atlas]
    {c : Census} (p : Port W D r c)
    (v : Vernal D (c.emblem H.p.l) (p H.p.toDonor).warrant)
    (s : H.Site D r) (cl : H.Clear D r b q) :
    Paid H b q := by
  have ha := s.range_a
  have deck := s.rank_side b
  have back := p.rankBacking s.viable ha deck cl
  exact ⟨Pulp.wallet (p H.p.toDonor) v s.viable deck cl ha, back, EyeYear.Atlas.paid back⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
