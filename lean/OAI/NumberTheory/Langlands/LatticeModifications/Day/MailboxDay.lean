module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PostClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Gains

/-!
# Mailbox in the daytime

Universal activation at the daytime deployment; ecology supplies
the actual warranty (`Day.ecology`), and this theorem exposes the
result in any usage context.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem mailbox [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Mailbox (t.W.fleet p) (t.c.emblem l) := by
  have := Lander.hatchKit
  filter_upwards [hatchEco, packed] with t eco eqp p hp e l h
  exact (eqp p hp e l h).mailbox (eco.winter p hp l).deep

end OAI.NumberTheory.Langlands.LatticeModifications.Day
