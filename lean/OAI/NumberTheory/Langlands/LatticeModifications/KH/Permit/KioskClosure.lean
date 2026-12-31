module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.KioskPlus
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.Moonshot
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.RunwayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Podium.EscortClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}

variable [Serre.Available.{0}] {D : Daylight S} {c : Census} {h : m.Warranty s l H}

attribute [local instance] Lander.printedKit sprintKit PIT.openWater

theorem Permit.coat (a : Permit D c h) : Coat D h := by
  exact a.coated a.posted (Podium.escort a a.posted)

theorem Permit.activate (a : Permit D c h) : KioskPlus D (c.emblem l) h := by
  exact a.opening a.coat (a.runway a.posted)

end OAI.NumberTheory.Langlands.LatticeModifications.KH
