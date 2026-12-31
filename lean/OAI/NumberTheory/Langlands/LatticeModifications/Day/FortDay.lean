module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Decor
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Decorate
import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Licensed.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Kiosk

/-!
# Daytime warrant

Wiring via actual kiosk/hatch.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter Fort
open scoped AG.Concrete Concrete

variable [DayKit]

theorem fortLicense :
    ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        Licensed t.d t.c h := by
  filter_upwards [Day.kiosk, mailbox] with t kiosk box p hp e l h
  exact ⟨kiosk p hp e l h, box p hp e l h⟩

theorem fortified :
    ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        Fortified t.d t.c h := by
  filter_upwards [fortLicense] with t L p hp e l h
  exact (L p hp e l h).fortified

theorem decorated :
    ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        Decorated t.d t.r t.c h := by
  have := XP.haveService
  have := Palm.haveLaw
  have := Author.printLaw
  filter_upwards [fortLicense, fortified] with t L Ft p hp e l h
  exact decorate (L p hp e l h) (Ft p hp e l h) _

end OAI.NumberTheory.Langlands.LatticeModifications.Day
