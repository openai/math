module

public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
import OAI.NumberTheory.Langlands.LatticeModifications.XP.DialAccord.Return
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnScale
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.CandelSurface
import OAI.NumberTheory.Langlands.LatticeModifications.XP.PeelingClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Shine via a kite

Same return as Gusts, with gate dial.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Podium

open ArithmeticIntersections Arith Supply Emission Couture Filter Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open XP

theorem core (W : Palace S) [W.Installed] [W.Equipped] [CableKit] :
    Core W := by
  intro P pol κ g o a rate h low I U d m src
  obtain ⟨k⟩ := h.raise src
  have s := low k.tgt
  have old := src.age h.toAwake
  have dst := k.tgt.age h.toFits h.warm
  have surface (a) : DialSurface κ (P.seat.lights o I) U g a m :=
    Costume.Yearly.Treasuries.dialSurface (x := P.seat.actors I)
      (fun _ => P.seat.bank o) (fun _ => ()) W.foundryReady.on
      (fun i => (old.lamp i).toFull)
      (.of_forall fun _ => h.ready.toStaffed) _ _ _ _
  have u : DialAccord κ k.c g m k.n (P.toll g) := by
    have rate := (h.toFits.brief k.b).quotients.sub src.sub
    refine dial_accord ?_ old.lamp s.aboard dst.lamp k.matched
      (calibratedYears (h.toFits.fueled _) src.ok)
      (calibratedYears (P.target_fueled _) k.tgt.ok) rate
    exact { old.aboard with
      refills := PIT.Station.refills_struck old.decks.daybreak (show κ < κ+2 by omega)
        (.of_forall (fun _ _ => id)) (fun _ => id) }
  obtain ⟨_, unary⟩ := s.unary
  rw [show P.toll g = _ from _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.slotScale_single _ unary] at u
  exact u.shining XP.peeling (fun _ => rfl) surface (k.twinkles h o) (k.plashes h o) s

end OAI.NumberTheory.Langlands.LatticeModifications.Podium
