module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActualRead.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Activate

/-!
# Frame arithmetic activation

To activate a number of arithmetic credentials at once,
use this bundled Day condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ActualRead

open _root_.Filter Author
open scoped AG.Concrete Concrete
variable [DayKit]

structure Earned (t : Day) : Prop where
  activation :
    ∀ p, t.S.Strong p → ∀ e (l : t.S.Scope p),
      (t.W.act p e).Warranty t.W.shop l (t.W.fleet p) ∧
      ∀ h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p),
        h.tape.Mailbox (t.W.fleet p) (t.c.emblem l) ∧
        ∀ {I : Type} (U : UFrame I) (b : Album h.tape U), b.H = t.W.fleet p → b.Range →
          b.Enlisted (t.c.emblem l) ∧
          ∀ a : b.Snap,
            (∀ g, a.Lane g → Worthy h a g) ∧
            (∀ z : a.Photo, z.Admitted (t.c.emblem l) → Worthy h a z.g)
  salary :
    ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ {I : Type} (U : UFrame I) y (a : Lander.Shooting h.tape U y) f,
      a.Booked f → Reckoner.Salary (B := t.W.bg) h a f
  border :
    ∀ p, t.S.Strong p → ∀ l : t.S.Scope p,
      Ingress.Border (t.c.emblem l) (t.W.fleet p)

theorem earned : ∀ᶠ t in Day.daytime, Earned t := by
  filter_upwards [activate, Reckoner.activate, OZero.ingress] with t a s b
  exact ⟨a,s,b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ActualRead
