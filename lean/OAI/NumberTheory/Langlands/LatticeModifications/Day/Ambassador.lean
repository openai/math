module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Jump
import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Grant
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser.DresserClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure

/-!
# Legation day closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem diplomatic :
    ∀ᶠ t in daytime, Legation.Diplomatic t.W := by
  have := Couture.Dresser.proved
  exact ecology.mono fun _ h => Legation.diplomatic h

theorem airport [Reamp.{0}] (t : Day) : Legation.Airport t.W := by
  have := ticketKit
  exact Legation.airport

end OAI.NumberTheory.Langlands.LatticeModifications.Day
