module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention.Weave.RetentionCoat

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

public theorem retentionAPITheorem : RetentionAPI := by
  constructor
  intro _ _ _ _ _ _ P h t ht
  obtain ⟨W,rfl⟩ := Retention.weave_exists P ht
  exact ⟨_,W.wears h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
