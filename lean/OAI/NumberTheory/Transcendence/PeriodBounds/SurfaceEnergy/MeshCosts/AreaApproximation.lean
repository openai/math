module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RegularPullback
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# AreaApproximation, slide: assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

theorem AreaApproximation.of_prerequisites [MetricVelocity.AreaLaw.{u}] : AreaApproximation.{u} where
  melt {X} _ _ _ _ {f} _ hf {ε} hε := by
    obtain ⟨g,hg,hp,lt⟩ := MetricVelocity.AreaLaw.exists_energy_lt isCompact_patch
      interior_ae_patch.symm hf (lt_add_of_pos_right (mapArea f patch) hε)
    exact ⟨g,⟨hg.contDiffOn,fun z _ => hp z⟩,lt.le⟩

theorem Slide.of_prerequisites [CuspComparison.{u}] [Sway.{u}] : Slide.{u} where
  jac {X} _ {f} p {z} hz := by
    let q := @SeparationQuotient.mk X _
    let e := fun z => z + p.a
    change mapJac (q ∘ f) z = mapJac (q ∘ p.g) (e z)
    have eq : EqOn (q ∘ f) ((q ∘ p.g) ∘ e) p.s :=
      fun _ hw => congrArg q (p.eqOn hw)
    have det : (fderiv ℝ e z).det = 1 := by
      rw [show fderiv ℝ e z = _ from ((hasFDerivAt_id (𝕜 := ℝ) z).add_const p.a).fderiv]
      exact LinearMap.det_id
    rw [mapJac,CuspComparison.germ (eq.eventuallyEq_of_mem (p.isOpen.mem_nhds hz)), ← mapJac,
      Sway.jac (q ∘ p.g) (e := e) (by unfold e; fun_prop) (det.symm ▸ one_ne_zero),
      det,abs_one,mul_one]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
