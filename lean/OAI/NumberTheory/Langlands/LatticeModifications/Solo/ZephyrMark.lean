module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel

/-!
# Picking a narrow torch

All syntax at a seat or donor only depends on the physical opals,
the year actor and its tailoring, the shop, and (at a donor) the widths.
A stationary opal at the seat is visited along the given turn, giving
the family of torch attachments on both sides.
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

namespace Seat

variable (x : Seat W)

abbrev Opals := W.bg.Opals S x.sys

variable [Reamp.{0}] (o : x.Opals)

abbrev bank := o.treasury W.shop x.tailor

abbrev candle : Torch x.year x.year.lamp :=
  (x.bank o).torch ()

abbrev lights (I : Type) : Narrow (x.years I) :=
  fun _ => x.candle o

end Seat

namespace Donor

variable (D : Donor W)

abbrev Opals := W.bg.Opals S D.out.sys

abbrev tailor (pol : D.act.Polished) := (D.act.issuer pol).tailor

variable [VelocityKit.{0}] (pol : D.act.Polished) (q : D.Opals)

abbrev bank : (D.plate pol).actor.Treasury :=
  q.treasury W.shop (D.tailor pol)

abbrev candle (w : ℝ) :
    Torch ((D.film pol).year w) ((D.film pol).year w).lamp :=
  (D.bank pol q).torch ((D.plate pol).win.view w)

abbrev lights (w : I → ℝ) : Narrow ((D.film pol).years w) :=
  fun i => D.candle pol q (w i)

end Donor

namespace Pulp

variable (P : Pulp W)

abbrev gift (o : P.seat.Opals) : P.Opals := o.visit P.turn

variable [VelocityKit.{0}] (pol : P.act.Polished) (o : P.seat.Opals)

abbrev glimmer (w : I → ℝ) := P.lights pol (P.gift o) w

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
