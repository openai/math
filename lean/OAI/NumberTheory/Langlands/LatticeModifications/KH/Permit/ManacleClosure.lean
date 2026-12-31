module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.ManacleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fillet
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure

/-!
# At actual KH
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

theorem Permit.manacle (P : Permit D c h) : Manacle D h := by
  have := Lander.printedKit
  have sprint := sprintKit
  exact P.secure

end OAI.NumberTheory.Langlands.LatticeModifications.KH
