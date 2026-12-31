module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.LanderKit.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial

/-!
# Tape equipment at every warranty
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

/-- Alias of `Day.ecology`. -/
theorem hatchEco : ∀ᶠ t in Day.daytime, t.W.Ecology t.c := by
  exact ecology

theorem packed :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Packed (V := (t.W.act p e).singer)
          (t.W.fleet p) (t.c.emblem l) (t.W.frost t.c).suit := by
  filter_upwards [hatchEco, perennial] with t eco per p hp e l h
  exact eco.gains t.hd per p hp e l

end OAI.NumberTheory.Langlands.LatticeModifications.Day
