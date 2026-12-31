module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Overtone
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Overtone.OvertoneProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.ChartClosure

/-!
# Shared Baton squeeze
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

theorem tuneLaw : TuneLaw := by
  have := chartLaw
  exact ⟨fun o => o.play⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
