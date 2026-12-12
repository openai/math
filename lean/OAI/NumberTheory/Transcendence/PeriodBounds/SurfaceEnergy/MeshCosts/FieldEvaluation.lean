module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields

/-!
# Helpers for field families

See also CoverCosts.Oars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

lemma eval_lip (X : Type*) [MetricSpace X] (z : Circle) :
    LipschitzWith 1 (fun f : C(Circle, X) => f z) :=
  LipschitzWith.of_dist_le_mul (fun f g => by simpa using ContinuousMap.dist_apply_le_dist (f := f) (g := g) z)

variable {ι : Type} {X : Type*} [MetricSpace X]
    {T' : Type*} {ℓ : ι → ℂ → T'} {L R : ℝ≥0}

lemma post_faces {Y : Type*} [MetricSpace Y] {f : T' → X}
    (hf : FaceLip L (fun j => f ∘ ℓ j)) {g : X → Y} (hg : LipschitzWith R g) :
    FaceLip (R * L) (fun j => (g ∘ f) ∘ ℓ j) :=
  fun j => hg.comp_lipschitzOnWith (hf j)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
