module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Nativity
import OAI.NumberTheory.Langlands.LatticeModifications.AbbeyService
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TimeLaw.TimeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NacelleLaw.GantryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! # Abbey at day -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

attribute [local instance]
  Price.InitialAPI.proved Lab.BookLaw.proved sealLaw
  Pair.Illum.CoreLaw.proved Pair.Illum.TimeLaw.proved
  XP.haveService DayLaw.proved haveCastLaw haveCanvasLaw
  PIT.NacelleLaw.proved XP.haveBoostLaw Emission.bareDepotLaw
  themeGrow XP.haveShineLaw XP.haveSpreadLaw ticketKit Dust.chartKit

theorem haveNativity [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Abbey t.W ∧ Nativity t.W := by
  filter_upwards [weather] with t h
  have := Morning.proved t.W
  have := h.1
  refine (fun m ↦ ⟨abbey m, nativity m⟩) ?_
  intro P v a
  have k := Morning.bright P a
  have l := Morning.lengths P
  exact ⟨v.duty.toAwake, k, l, CurtainLaw.proved k.current.join⟩

theorem haveAbbey [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Abbey t.W := by
  exact haveNativity.mono fun _ h ↦ h.1

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
