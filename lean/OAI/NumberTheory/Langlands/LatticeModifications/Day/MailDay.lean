module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Performer
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Imperial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Gains
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak.VentClosure

/-!
# Full mail

Core performer credential for actual Era tape and equipment
at arbitrary imperial sovereign.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete Wall.OnPeak

theorem mail [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        ∀ g : Sovereign, g.Imperial →
          h.tape.Mail (t.W.fleet p) ⟨t.c, g⟩ := by
  have := Persona.careerLaw
  have := Mandate.callKit
  have := Wall.OnPeak.ventLaw
  filter_upwards [census_basic, packed, mailbox] with t basic gains box p hp e l h g hi
  have eqp := gains p hp e l h
  have hbox := box p hp e l h
  refine ⟨hbox, ?_, Persona.CareerLaw.agency l basic hi.reigns hi.vantage hi.proper, eqp.cafe⟩
  have hr := t.W.rigorous p
  have hw : (t.W.fleet p).SweepLaw.{0} := t.W.sweep p
  refine Mandate.CallKit.canon basic hi.reigns hi.vantage hr
    (Worth.service hr hw t.hd hp hi.prosperous l)
    (Bay.stock hr hw t.hd hp l) eqp ?_
  intro _ _ b eq _ ge high deep
  have mb : h.tape.Mailbox b.H (t.c.emblem l) := by rw [eq]; exact hbox
  exact (mb.enlisted (b := b) ⟨ge, high, deep⟩).folio

end OAI.NumberTheory.Langlands.LatticeModifications.Day
