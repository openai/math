module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ReflectionLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PairCancellation


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

namespace Records

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]

variable (R : Records X)
include R

private theorem exists_letter : ∃ b : (ℂ → X) → ℝ, Letter b := by
  obtain ⟨b,h,-⟩ := R.patchTariff.exists_letter R
  exact ⟨b,h⟩

end Records

public theorem Letters.of_prerequisites [Register.{u}] : Letters.{u} :=
  ⟨fun X _ _ _ _ _ _ _ => Records.exists_letter (Register.records X)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
