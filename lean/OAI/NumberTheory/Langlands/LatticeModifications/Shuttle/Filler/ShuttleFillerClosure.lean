module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.Wisp
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.ShuttleFillerProof

/-!
Closure for free width-zero insertions.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

theorem wispLaw : WispLaw := by
  exact ⟨fun hp _ h hr => freely hp h hr⟩

theorem law : Law := by
  exact wispLaw.filler

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
