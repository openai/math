module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MetricChange
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarIntegrals
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocallyFiniteGluing

/-!
# Bills for primitives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

theorem Wash.of_prerequisites [CuspComparison.{u}] [Scale.{u,u}] [Sway.{u}] [Hull] : Wash.{u} where
  bills h := {
    measurable := fun hs hf => (cost_loc h hs hf).aestronglyMeasurable.aemeasurable
    integral := cost_loc h
    range := cost_range h
    hasPaste := by
      intro S _ _ _ _ _ T _ _ _ p ρ f hp hol hm eqv hf
      refine deep_paste hp.cover.isLocalHomeomorph hp.surj
        (fun c => cost_loc h c.open_source (hf c)) ?_
      intro _ _ e
      obtain ⟨γ,hγ⟩ := hp.transitive e
      have j := Hull.deck_hol hol hp.cover γ
      exact ⟨γ,hγ,j,change_flat_dye h _ j hf (ρ γ).isometry (hm γ) (eqv γ)⟩
    hasPasteId := by
      intro S _ _ _ _ _ _ hf
      refine deep_paste (Homeomorph.refl S).isLocalHomeomorph Function.surjective_id
        (fun c => cost_loc h c.open_source (hf c)) ?_
      have j : Hol (Homeomorph.refl S) := contMDiff_id
      intro _ _ e
      exact ⟨1,e,j,change_flat_dye h _ j hf isometry_id
        (fun _ _ _ _ => Filter.EventuallyEq.refl _ _) (fun _ => rfl)⟩
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
