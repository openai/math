module

public import OAI.Yamabe.Conformal.MetricAgreement
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
# Riemannian volume in charts

For metrics with matching coefficients, Riemannian volume has density
`√(det g)` in every preferred chart. These local descriptions uniquely
determine the global measure.
-/

namespace OAI

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Yamabe.SmoothMetric.IsVolume

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Uniqueness: measures agree if they agree on each chart. -/
public theorem unique {g : SmoothMetric X} {μ ν : Measure X}
    (hμ : g.IsVolume μ) (hν : g.IsVolume ν) : μ = ν := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : X ↦ (chartAt Coord4 x).source) fun x ↦
      (chartAt Coord4 x).open_source.mem_nhds (mem_chart_source _ x)
  refine Measure.ext_of_biUnion_eq_univ hs hcov fun x _ ↦ ?_
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  let c := chartAt Coord4 x
  have hm : MeasurableSet (c.target ∩ c.symm ⁻¹' t) := by
    rw [← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
      (c.continuousOn_symm.domRestrict.measurable ht)
  have heq : t ∩ c.source = c.symm '' (c.target ∩ c.symm ⁻¹' t) := by
    rw [image_inter_preimage, c.symm_image_target_eq_source, inter_comm]
  rw [heq]
  exact (hμ x _ hm inter_subset_left).trans (hν x _ hm inter_subset_left).symm

end Yamabe.SmoothMetric.IsVolume

namespace Yamabe.Conformal.MetricAgreement

open Manifolds Yamabe

venue X E4
variable [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X] [CompatibleCharts (𝓡 4) X]
variable {g : SmoothMetric X} {G : Riemannian X}

/-- Chart formula for the volume measure. -/
public theorem isVolume (h : MetricAgreement g G) : g.IsVolume G.volumeMeasure := by
  intro x s hs hsub
  let c := chartAt Coord4 x
  let H := G.pull c.symm
  have hd : Module.finrank ℝ Coord4 = Module.finrank ℝ E4 := rfl
  have hsmooth : SmoothOn 1 c.symm c.target :=
    fun _ hy ↦ ((localInverse_chart_symm hy).smoothAt.of_le le_top).smoothWithin
  -- Transfer to coordinates.
  have cov : ChangeOfVariables H.volumeMeasure G.volumeMeasure c.symm s (fun _ ↦ 1) := by
    refine Riemannian.cov_isometry_subset hd
      (uniqueDiffOnLeaves_of_isOpen c.open_target) hsmooth hsub hs
      (c.symm.injOn.mono hsub) fun y hy ↦ ?_
    rw [Riemannian.pullWithin, diffWithin_of_mem _ (c.open_target.mem_nhds (hsub hy))]
    rfl
  have eq : G.volumeMeasure (c.symm '' s) = H.volumeMeasure s := by simpa using cov.measure_image
  rw [eq]
  -- Volume in a Euclidean space, using the coordinate frame.
  rw [Riemannian.volumeMeasure_apply_unitFrame
    (Density.UnitFrame.orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ)) H hs]
  refine setLIntegral_congr_fun hs fun y hy ↦ ?_
  rw [h.coefficients (hsub hy), Gram.density, Gram.gramMatrix, Density.col_ofCol]
  simp only [coefficientMatrix, EuclideanSpace.basisFun_apply, SmoothMetric.e, H, c]

public theorem volume_unique (h : MetricAgreement g G) : ∃! μ, g.IsVolume μ :=
  ⟨G.volumeMeasure, h.isVolume, fun _ h' ↦ SmoothMetric.IsVolume.unique h' h.isVolume⟩

public theorem vol (h : MetricAgreement g G) : g.vol = G.volumeMeasure :=
  SmoothMetric.IsVolume.unique (Classical.epsilon_spec h.volume_unique.exists) h.isVolume

end Yamabe.Conformal.MetricAgreement

end OAI
