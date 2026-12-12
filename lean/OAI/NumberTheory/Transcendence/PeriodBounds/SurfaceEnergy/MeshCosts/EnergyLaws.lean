module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor

/-!
# Inputs from MetricVelocity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

theorem Dry.of_prerequisites.{u} : Dry.{u} where
  zero := mapJac_zero

theorem Scale.of_prerequisites.{u,v} : Scale.{u,v} where
  jac h _ _ := mapJac_scale (.of_forall fun _ => h.dist_eq _ _)
  dir h _ _ _ := dirichlet_scale (.of_forall fun _ => h.dist_eq _ _)

theorem Sway.of_prerequisites.{u} : Sway.{u} where
  dir _ _ _ he hd _ _ _ _ _ ha := dirichlet_comp he hd ha
  jac _ _ _ he := mapJac_comp he

theorem CuspComparison.of_prerequisites.{u} : CuspComparison.{u} where
  germ := qField_congr
  le h _ := mapJac_le_dirichlet h
  flat := locallyIntegrableOn_dirichlet_one_open
  area hf := integrableOn_mapJac isCompact_patch interior_ae_patch.symm (fun _ _ =>
    ⟨_,_, self_mem_nhdsWithin, hf.choose_spec⟩)
  dir hg _ hf := integrableOn_dirichlet isCompact_patch interior_ae_patch.symm
    (fun _ _ => ⟨_,_, self_mem_nhdsWithin, hf.choose_spec⟩)
    hg.1.continuousOn (fun _ hz => (hg.2 _ hz).ne')
  bound {g} hg L := by
    obtain ⟨C,h⟩ := (isCompact_patch.image_of_continuousOn
      (Op.continuousOn_distortion hg.1.continuousOn fun _ hz => (hg.2 _ hz).ne')).bddAbove
    refine ⟨(L:ℝ)^2 * C, fun hf => ?_⟩
    rw [Measure.restrict_congr_set interior_ae_patch.symm]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact (dirichlet_lipschitz_bound hf (mem_interior_iff_mem_nhds.mp hz)).trans
      (mul_le_mul_of_nonneg_left (h ⟨z, interior_subset hz,rfl⟩) (sq_nonneg _))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
