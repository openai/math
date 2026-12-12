module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RegularPullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth regular maps preserve a.e. statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff Topology

lemma ae_pull
    {s t : Set ℂ} (hs : IsOpen s) (ht : MeasurableSet t)
    {e : ℂ → ℂ} (m : MapsTo e s t)
    (he : ContDiffOn ℝ ∞ e s) (hd : ∀ z ∈ s, (fderiv ℝ e z).det ≠ 0)
    {P : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict t, P z) :
    ∀ᵐ z ∂volume.restrict s, P (e z) := by
  refine ae_here fun z hz => ?_
  have a : ContDiffAt ℝ 1 e z := (he.contDiffAt (hs.mem_nhds hz)).of_le (by simp)
  let L := (fderiv ℝ e z).toContinuousLinearEquivOfDetNeZero (hd z hz)
  have hd' : HasFDerivAt e (L : ℂ →L[ℝ] ℂ) z := (a.differentiableAt one_ne_zero).hasFDerivAt
  let f := a.localInverse hd' one_ne_zero
  have inv : ∀ᶠ w in 𝓝 z, f (e w) = w :=
    (a.hasStrictFDerivAt' hd' one_ne_zero).eventually_left_inverse
  obtain ⟨d, sub, op, zin⟩ := mem_nhds_iff.mp (inter_mem (hs.mem_nhds hz)
    (inv.and (a.continuousAt.eventually ((a.to_localInverse hd' one_ne_zero).eventually (by simp)))))
  refine ⟨d,op,zin,?_⟩
  let n := {w ∈ e '' d | ¬ P w}
  have nd : DifferentiableOn ℝ f n := by
    rintro _ ⟨⟨w,hw,rfl⟩,_⟩
    exact ((sub hw).2.2.differentiableAt one_ne_zero).differentiableWithinAt
  have zero : volume n = 0 := by
    rw [ae_restrict_iff' ht, ae_iff] at h
    refine measure_mono_null ?_ h
    rintro _ ⟨⟨_,hw,rfl⟩,p⟩ hp
    exact p (hp (m (sub hw).1))
  rw [ae_iff, Measure.restrict_apply' op.measurableSet]
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume nd zero)
  rintro w ⟨p,hw⟩
  exact ⟨e w,⟨mem_image_of_mem _ hw,p⟩,(sub hw).2.1⟩

theorem Hop.of_prerequisites : Hop := ⟨ae_pull⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
