module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Store
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.PeelingClosure

/-!
# Fortifying an actual kiosk

Assembly using activations of earlier laws.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {m : Actual B p} {H : Fleet B.rates p} {h : m.Warranty s l H}

theorem Licensed.fortified {D : Daylight S} {c : Census} (L : Licensed D c h) :
    Fortified D c h := by
  have := PIT.shadeTools
  have := Wall.Bunker.estateAPI l.ground
  have := Bakery.kit_closed
  have := Author.Closure.linkKit
  exact serve XP.peeling L

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
