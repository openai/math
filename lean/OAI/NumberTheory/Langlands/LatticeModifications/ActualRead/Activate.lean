module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Worthy
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty

/-!
# Frame activation

Annual qualification on every Actual Frame.
(Even without CI here; for use in certified stations see CI convention.)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

open _root_.Filter Author
open scoped AG.Concrete Concrete

theorem activate [DayKit] :
  ∀ᶠ (t : Day) in Day.daytime,
    ∀ p, t.S.Strong p → ∀ e (l : t.S.Scope p),
      (t.W.act p e).Warranty t.W.shop l (t.W.fleet p) ∧
      ∀ h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p),
        h.tape.Mailbox (t.W.fleet p) (t.c.emblem l) ∧
        ∀ {I : Type} (U : UFrame I) (b : Album h.tape U), b.H = t.W.fleet p → b.Range →
          b.Enlisted (t.c.emblem l) ∧
          ∀ a : b.Snap,
            (∀ g, a.Lane g → Worthy h a g) ∧
            (∀ z : a.Photo, z.Admitted (t.c.emblem l) → Worthy h a z.g) := by
  filter_upwards [Day.mailbox, Day.ecology] with t box eco
  intro p hp e l
  refine ⟨eco.warranty p hp e l, ?_⟩
  intro h
  have post := box p hp e l h
  refine ⟨post, ?_⟩
  intro I U b aligned r
  have post' : h.tape.Mailbox b.H (t.c.emblem l) := by rw [aligned]; exact post
  have eb := post'.enlisted r
  exact ⟨eb, fun a => ⟨worthy h a eb, fun _ hz => worthy h a eb _ hz.lane⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead
