module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Surfaces admit smooth conformal metrics

Cf. SchwarzBounds/Soft.exists_weight (there continuous metrics on general lines,
compact surfaces), BallAverages/Metric, Geo.Analytic.Bump. Here we directly glue
stretch factors, on any surface. In particular, adapting a few lines
of real-smooth manifold boilerplate from PeriodBounds.SurfaceEnergy.MeromorphicJets.Cutoffs;
not importing to keep this foundation-level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

theorem nonempty_gown (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] :
    Nonempty (ConformalMetric S) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := by
    apply isManifold_of_contDiffOn
    intro e d he hd
    have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℂ)) he hd
    exact ContDiffOn.restrict_scalars ℝ hc.1
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    isClosed_univ (fun c : Tile S => c.target) (fun c => c.open_target)
    (fun x _ => mem_iUnion.mpr ⟨_, Tile.mem_here x⟩)
  have in_t {x : S} (i : Tile S) (hi : ρ i x ≠ 0) : i ∈ ρ.fintsupport x :=
    (ρ.mem_fintsupport_iff ..).mpr (subset_closure hi)
  have target {x : S} (i : Tile S) (hi : i ∈ ρ.fintsupport x) : x ∈ i.target :=
    hρ i ((ρ.mem_fintsupport_iff ..).mp hi)
  refine ⟨fun c z => ∑ i ∈ ρ.fintsupport (c z),
    ρ i (c z) * ‖deriv (i.symm ∘ c) z‖, ?_, ?_, ?_⟩
  · intro c z hz
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c z :=
      contMDiffAt_iff.mpr ⟨c.continuousAt hz,
        ((contMDiffAt_iff.mp (c.hol hz)).2.of_le le_top).restrict_scalars ℝ⟩
    have : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ ρ.fintsupport (c z),
        ρ i (c w) * ‖deriv (i.symm ∘ c) w‖) z := by
      refine ContDiffAt.sum fun i hi => ?_
      exact (contMDiffAt_iff_contDiffAt.mp (((ρ i).contMDiff _).comp z hc)).mul
        (((c.analytic_change i hz (target i hi)).deriv.contDiffAt.restrict_scalars ℝ).norm ℂ
          (c.deriv_change_ne i hz (target i hi)))
    refine (this.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(c.continuousAt hz).eventually (ρ.eventually_fintsupport_subset (c z))]
      with w hw
    exact Finset.sum_subset hw (fun i _ hi =>
      by rw [show ρ i (c w) = 0 from not_ne_iff.mp (mt (in_t i) hi), zero_mul])
  · intro c z hz
    obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ (c z))
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (ρ.nonneg ..) (norm_nonneg _))
      ⟨i, in_t i hi.ne', mul_pos hi (norm_pos_iff.mpr (c.deriv_change_ne i hz
        (target i (in_t i hi.ne'))))⟩
  · intro c d z hz ht
    rw [d.right_inv ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : (i.symm ∘ d) ∘ d.symm ∘ c =ᶠ[𝓝 z] i.symm ∘ c :=
      ((c.continuousAt hz).eventually (d.eventually_right_inverse ht)).mono
        (fun _ h => congrArg i.symm h)
    have ha : AnalyticAt ℂ (i.symm ∘ d) ((d.symm ∘ c) z) :=
      d.analytic_change i (d.map_target ht) (by rw [Function.comp_apply, d.right_inv ht]; exact target i hi)
    rw [← he.deriv_eq, deriv_comp _ ha.differentiableAt
      (c.analytic_change d hz ht).differentiableAt, norm_mul, mul_assoc]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
