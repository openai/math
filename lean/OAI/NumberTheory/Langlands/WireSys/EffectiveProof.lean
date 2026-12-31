module

public import OAI.NumberTheory.Langlands.WireSys.Effective
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.WireSys.Reduction
import OAI.NumberTheory.Langlands.WireSys.Universal

/-! Existence of an effective reduction. -/

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc

public theorem effectiveTheorem : EffectiveTheorem := by
  intro C _ S _ _ G _ _ _ _ _ X p hp
  obtain ⟨H, _, _, _, _, _, q, hq, hr, he⟩ := hp.exists_rigid
  exact ⟨H, _, _, inferInstance, _, inferInstance, q, hq.effective hr, he⟩

end OAI.NumberTheory.Langlands.WireSys
