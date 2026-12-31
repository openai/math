module

public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification

import OAI.NumberTheory.Langlands.LubinTower.Jumps
import OAI.NumberTheory.Langlands.LocalAssembly.Ramification
import OAI.NumberTheory.Langlands.Ram.EndField
import OAI.NumberTheory.Langlands.LocalReciprocityClosure

/-!
# Ramification law for local reciprocity (closure)
-/

public section

namespace OAI.NumberTheory.Langlands

theorem localRamificationLaw : LocalRamificationLaw := by
  have := localReciprocity
  have := lubinLaw
  constructor
  intro K _ _ _ r
  obtain ⟨x,hx⟩ := LubinTower.exists_tower (π := uniformizer K) (ord_uniformizer K)
  refine LocalAssembly.ramification K hx r (fun hr n => ?_)
  rw [Ram.relIndex_fixing_upper]
  exact (hx.jumps n).size_at r hr

end OAI.NumberTheory.Langlands
