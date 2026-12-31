module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Gains

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open _root_.Filter
open scoped AG.Concrete Concrete
variable [DayKit]

theorem activate :
    ∀ᶠ (t : Day) in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ {I : Type} (U : UFrame I) y (a : Lander.Shooting h.tape U y) f,
      a.Booked f → Salary (B := t.W.bg) h a f := by
  filter_upwards [Day.hatchEco, Day.packed] with t eco pack p hp e l h I U y a f b
  exact salary (B := t.W.bg) h a f (eco.winter p hp l).warming (pack p hp e l h).auth b

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
