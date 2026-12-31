module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Patio
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.PatioProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Sky
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.XP.PeelingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser.DresserClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter Couture
open scoped AG.Concrete Concrete

theorem weather [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Desk t.W ∧ Gusts t.W := by
  let := ticketKit
  let := cableKit
  let := Dresser.proved
  let := Supply.standardLaw
  filter_upwards [Day.ecology, Day.perennial] with t h per
  have tempo : Rush.tempo.Valid := Rush.tempo_valid Supply.StandardLaw.main_valid
  exact ⟨desk tempo fun d => (h.gains t.hd per d.p d.strong d.e d.l).house.toWarm,
    gusts _ XP.peeling⟩

theorem sun [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Patio t.W := by
  let := cableKit
  let := Supply.Vacuum.VacuumKit.proved
  filter_upwards [Day.ecology, Day.perennial, weather] with t h per both
  let := both.1
  exact patio fun d => (h.gains t.hd per d.p d.strong d.e d.l).cafe

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
