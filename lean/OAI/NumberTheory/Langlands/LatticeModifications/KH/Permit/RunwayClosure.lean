module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ignite.RunwayProof
import OAI.NumberTheory.Langlands.LatticeModifications.XP.PeelingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WashClosure

/-!
# KH campaign ignition
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

variable [Serre.Available.{0}] {D : Daylight S} {c : Census} {h : m.Warranty s l H}

theorem Permit.runway (a : Permit D c h) (p : Post D (c.emblem l) h) :
    Runway D (c.emblem l) h := by
  have := Paycheck.paycheckKit
  have := sprintKit
  have := Lander.printedKit
  have := Custodian.printingKit
  have := Custodian.looseKit
  exact Ignite.industry XP.peeling a p

end OAI.NumberTheory.Langlands.LatticeModifications.KH
