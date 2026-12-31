module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne

/-!
# Wage at an actual booth or at rank

Both based on the actual warranty tape. Actual wage is at a specific width.
Rank wage is net pay with the actual widths, through the bank.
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

variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (P : Pulp W) {g : Rise P.l Unit}

abbrev gauge (z : g.Tags) (G : Face) : Dial (g.shape g.base) G :=
  (g.solo z).dial (g.solo_sound z) G (P.t.sched.paint G)

variable (z : g.Tags) (G : Face) (j : ℕ) {D : Diadem g} (k : Crown D) (c : Seal.Mode)

abbrev plateStage := (k.table z).plain G (P.t.sched.paint G)

variable [Payroll W] [W.Installed]

abbrev badge {w : ℝ} (h : 1 ≤ w) (d : Deck frame)
    (m : (P.script.theme Index).Records) :=
  (P.slot.snap h P.t d m).capture j (P.plateStage z G k)

abbrev widthWage {w : ℝ} (h : 1 ≤ w) (d : Deck frame)
    (m : (P.script.theme Index).Records) :=
  ((P.badge z G j k h d m).bounty c : (D.A.alcove (P.gauge z G)).Bounty _)

def till (j : ℕ) (k : Crown D) (c : Seal.Mode) : P.Bank P.pol G c (D.A.alcove (P.gauge z G)) where
  localWidth w := if h : 1 ≤ w then
    P.widthWage z G j k c h {(P.terminal P.pol).card} (P.terminal P.pol).data
  else ⟨fun _ _ _ => 0⟩

abbrev rankWage (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) :=
  (P.till z G j k c).receive b w i

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
