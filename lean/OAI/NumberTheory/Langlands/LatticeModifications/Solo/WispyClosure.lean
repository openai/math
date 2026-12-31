module
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FortDay
import OAI.NumberTheory.Langlands.LatticeModifications.BoothAPI.BoothClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WidthPayor.Bonus
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief.ID
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.WidthClosure

/-! # Day payment policy -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter
open scoped AG.Concrete Concrete

theorem payday [DayKit] :
    ∀ᶠ t in Day.daytime, Payroll t.W := by
  filter_upwards [Day.ecology, Day.mailbox] with t h mail
  exact ⟨fun d => h.warranty d.p d.strong d.e d.l,
    fun d => (mail d.p d.strong d.e d.l (h.warranty d.p d.strong d.e d.l)).toSlot⟩

theorem payor [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Payor t.W t.d t.r t.c := by
  let := Price.InitialAPI.proved
  let := Lab.BookLaw.proved
  let := sealLaw
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  let := XP.havePyreLaw
  let := Dust.chartKit
  let := BoothAPI.proved
  filter_upwards [Day.port, Day.mailbox, Day.decorated, weather] with t port mail shop both payroll
  let := both.1
  let := both.2
  refine WidthPayor.promote ⟨port, ?_, ?_⟩
  · intro P _ _ _ _ _ _ E _ h _ _ act
    exact E.issue (mail P.p P.strong P.e P.l (Payroll.warranty P.toDonor)) h act
  · intro P g z _ _ _ _ E _ h _ _ act _ _ _ _ clear _ aligned _ ha mode mode'
    have beta : z = Filigree.beta g := by
      funext i
      exact congrArg FieldSetup.Scope.Quake.tag (E.quake.symm.trans clear.pins)
    subst z
    obtain ⟨_, focus⟩ := P.slot.focus h (E.spots act)
    exact (shop P.p P.strong P.e P.l (Payroll.warranty P.toDonor)).grant
      (b := P.slot.booth h) rfl (P.slot.booth_range h)
      (by unfold Rush.frame UFrame.bindConst; infer_instance) focus act.covers
      clear (port P.toDonor).ignition.fuel E.cut E.accept aligned ha mode mode'

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
