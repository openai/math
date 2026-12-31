module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Dies

/-! Consulate day provision. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Filigree _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem envoy :
    ∀ᶠ t in daytime,
      Envoy t.d (fun l => t.c.emblem l) t.W.good := by
  filter_upwards [solarium,tradeRow] with t sol row
  intro W _ _ R M s
  exact Filigree.envoy (H := fun l => t.c.emblem l) sol.treaty
    (fun o l g => ⟨(row _ _ g).1.2.2, (row _ _ g).2.2⟩) s

end OAI.NumberTheory.Langlands.LatticeModifications.Day
