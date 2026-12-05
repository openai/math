module

public import OAI.Yamabe.Surgery.Drilling.TaperLinks
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Gauss
public import OAI.Yamabe.Surgery.Drilling.TaperSmooth
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper.Transport

open Yamabe.Manifolds MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

public lemma volumes_ok : Volumes where
  finite := Riemannian.SmoothMetric.isLocallyFiniteMeasure (standard_smooth 0)
  integral_eq hR t f := by
    have h := Riemannian.cov_relativeDensity measurable_region
      (Bundle.SmoothFiberMetric.smoothFiberMetricOn (standard_smooth 0)) (Bundle.SmoothFiberMetric.smoothFiberMetricOn (geometry_smooth hR 0 t))
    have he := h.integral_image f
    rw [Set.image_id, rel_standard] at he
    exact he

end Yamabe.Surgery.Drilling.Taper.Transport

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper.Transport

open Yamabe.Manifolds Yamabe.TorusCap Profiles Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private lemma scale {R t t' z d : ℝ} {g : ℝ → ℝ} {w : ℂ × CoreTorus}
    (hR : 1 ≤ R) (hw : 0 < ‖w.1‖) (h : Comparison R t ‖w.1‖ t' z d g) :
    ∃ v : ℂ × CoreTorus, ‖v.1‖ = g ‖w.1‖ ∧ z^2 * scalar R t w = scalar 1 t' v := by
  obtain ⟨x,F,G,hFx,hGx,hF,hG,iF,iG,he⟩ := local_maps polar_ok hw h
  refine ⟨G x, hGx, ?_⟩
  have hF3 : SmoothAt 3 F x := (hF x).of_le le_top
  have hG3 : SmoothAt 3 G x := (hG x).of_le le_top
  have hz : 0 < z^2 := sq_pos_of_pos h.scale_pos
  rw [mul_comm, ← eq_div_iff hz.ne', ← hFx]
  calc
    scalar R t (F x) = ((geometry R t).pull F).scalar x :=
      (Riemannian.scalar_pull hF3 iF (geometry_smooth hR 2 t _)).symm
    _ = Riemannian.scalar (z^2 • (geometry 1 t').pull G) x :=
      Riemannian.scalar_congr he
    _ = ((geometry 1 t').pull G).scalar x / z^2 :=
      Riemannian.scalar_smul (Bundle.SmoothFiberMetricAt.pullRiem (geometry_smooth le_rfl 2 t' _) hG3 iG.injective) hz
    _ = scalar 1 t' (G x) / z^2 :=
      congrArg (· / z^2) (Riemannian.scalar_pull hG3 iG (geometry_smooth le_rfl 2 t' _))

public theorem scalars_ok : Scalars scalar where
  continuous hR := ((metric_fam hR).smooth_scalarFam ⊤).continuous
  congr h := by unfold scalar geometry; rw [h]
  cigar w hw := by
    have he : scalar 1 1 w = (Solder.metric (DiskBundle.ambient .old)).scalar w := by
      apply Riemannian.scalar_congr
      have hl : ‖w.1‖ < 5/4 := hw.trans_lt (by norm_num)
      filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hl)] with v hv
      exact congrArg (Gram.pull · (Gram.std E4)) (solder_end le_rfl le_rfl (le_of_lt hv))
    rw [he, curvature_identities.scalar_ambient]
    exact mul_nonneg (by norm_num) (coordinate_identities.gauss_nonneg ..)
  scale := scale

end Yamabe.Surgery.Drilling.Taper.Transport

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.Manifolds Yamabe.TorusCap MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

public theorem scalar_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t : ℝ, ∀ w : ℂ × CoreTorus,
      ‖w.1‖ ≤ 10 → -C ≤ (Solder.metric (solder R t)).scalar w := by
  exact Transport.scalars_ok.lower

public theorem cost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t : ℝ,
      let g := Solder.metric (solder R t)
      (∫ w in {w : ℂ × CoreTorus | ‖w.1‖ < 8}, (max 0 (-g.scalar w)) ^ 2 ∂g.volumeMeasure) ≤
        C * Real.exp (-2*R) := by
  exact Transport.negative_scalar_energy_bound Transport.scalars_ok Transport.volumes_ok

public theorem volume_flat :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R →
      (Solder.metric (flat R)).volumeMeasure.real {w : ℂ × CoreTorus | ‖w.1‖ < 8} ≤
        C * Real.exp (-2*R) := by
  exact Transport.initial_volume Transport.volumes_ok

end Yamabe.Surgery.Drilling.Taper

end OAI
