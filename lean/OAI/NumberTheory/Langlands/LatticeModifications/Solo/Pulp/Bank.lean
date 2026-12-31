module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack

/-!
# Paying by actual widths

A bank issues a bounty with a given chart book at each actual width.
Across an appointment we group these and receive at the seat. In
particular the bank can be run with no narrow coupon chosen yet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open Ordnance.ChartBook

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {R : Roster} {X : Wall.Shape R} {A : Ordnance X}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (P : Pulp W) (pol : P.act.Polished) (g : Face) (c : Seal.Mode)

/-- Terminal endpoint at the actual donor. -/
abbrev window (w : ℝ) :=
  (P.film pol).terminal (bareDepot W.bg.N.op c) g P.face P.t w

structure Bank (d : A.ChartBook g) where
  localWidth (w : ℝ) : d.Bounty (P.window pol g c w)

variable {P pol g c}

/-- Bounty at rank. Wages here are net (divided by `P.toll g`). -/
def Bank.receive {d : A.ChartBook g} (p : P.Bank pol g c d)
    (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) :
    d.Bounty ((bareDepot W.bg.N.op c).hub (P.seat.years I) g i) :=
  (Bounty.group V (fun j => p.localWidth (w j))).back
    (P.direct pol (bareDepot W.bg.N.op c) g b w i)
    (P.toll g)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
