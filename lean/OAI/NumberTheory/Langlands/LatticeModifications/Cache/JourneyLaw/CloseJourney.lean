module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Finish

/-! Journey crossings for funded trolleys. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

theorem JourneyLaw.proved : JourneyLaw := by
  exact ⟨Trolley.crossings⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
