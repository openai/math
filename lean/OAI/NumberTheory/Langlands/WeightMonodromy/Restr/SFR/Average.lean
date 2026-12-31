module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.AvAPI
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer.Law.Level
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Mixer

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

public theorem averaging [Serre.Available.{0}] : Averaging := by
  intro C D _ _ _ _ V A G Y Ω _ _ _ _ _ _ _ F P h
  obtain ⟨C', D', _, _, _, _, B, P', e⟩ := mixer P (A → ℝ)
  obtain ⟨X, hX⟩ := h.exists_ground B
  exact ⟨C', D', inferInstance, inferInstance, inferInstance, inferInstance, X, P', hX, e⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
