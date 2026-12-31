module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exposure.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

/-! Exposure: activation at Day. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exposure

open _root_.Filter
open scoped AG.Concrete Concrete

theorem exposure [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime,
      t.W.Excellent ∧ t.W.Equipped ∧ t.W.Installed ∧ Ready t.W t.d t.r t.c := by
  filter_upwards [Solo.weather, Day.port] with t h p
  have := h.1
  have g := h.2
  have m := Solo.Morning.proved t.W
  exact ⟨inferInstance, inferInstance, inferInstance, ready p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exposure
