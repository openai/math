module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Buffet
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Deploy
import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.GalleyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.TwillLaw.TwillClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.LagoonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure

/-! Sleeve closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas

open scoped AG.Concrete Concrete

theorem buffet [DayKit] [Reamp.{0}] : ∀ᶠ t in daytime, FolioSleeve.Buffet t.W := by
  have := Dust.chartKit
  have := FolioSleeve.TwillLaw.proved
  have := FolioSleeve.lagoonLaw
  have := ticketKit
  have := Ribbon.api
  filter_upwards [CloudKitchen.galley] with t g
  exact FolioSleeve.buffeted g (Vitrine.valid_bias t.W.B)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
