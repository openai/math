module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.StandardCharts

/-!
# Dyadic panel identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X]

lemma panel_det (p : Panel n) (z) : (fderiv ℝ p.map z).det = MetricMesh.step n ^ 2 := by
  rw [(p.hasFDerivAt z).fderiv, det_scaled, ← p.abs_scale, sq_abs,
    show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one]

lemma panel_ne (p : Panel n) (z) : (fderiv ℝ p.map z).det ≠ 0 := by
  rw [panel_det]; exact pow_ne_zero _ (step_pos n).ne'

lemma panel_beta {B : Form X} (h : B.Local) {f : ℂ → X} (hf : Thick f) (p : Panel n) :
    B.total f p.piece = B.total (f ∘ p.map) patch := by
  rw [Form.total, Form.total, Panel.piece, p.integral_image, smul_eq_mul,
      ← integral_const_mul, vol_patch]
  refine integral_congr_ae ?_
  filter_upwards [h.natural isOpen_interior isOpen_interior p.mapsTo_interior
    p.contDiff.contDiffOn (fun z _ => panel_ne p z) hf.loc (show EqOn (f ∘ p.map) _ _ from fun _ _ => rfl)] with z e
  rw [e, panel_det, mul_comm]

theorem Comb.of_prerequisites [CuspComparison.{u}] : Comb.{u} where
  stays h n f hf := by
    symm
    exact (Panel.integral_eq_sum ((as_drop h).integrable hf) n).trans
      (Finset.sum_congr rfl fun p _ => panel_beta h hf p)

variable [Sway.{u}]

lemma panel_area (f : ℂ → X) (p : Panel n) :
    mapArea f p.piece = mapArea (f ∘ p.map) patch := by
  rw [mapArea, mapArea, Panel.piece, p.integral_image, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_patch fun z _ => ?_
  rw [Sway.jac f (p.contDiff.contDiffAt.of_le (by simp)) (panel_ne p z), panel_det,
    abs_of_nonneg (sq_nonneg _), mul_comm]

lemma panel_energy {g} (hg : Good g) (f : ℂ → X) (p : Panel n) :
    energy g f p.piece = energy (g ∘ p.map) (f ∘ p.map) patch := by
  rw [energy, energy, Panel.piece, p.integral_image, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_patch fun z hz => ?_
  have d := (hg.2 _ (p.mapsTo hz)).ne'
  rw [Sway.dir f (p.contDiff.contDiffAt.of_le (by simp)) (panel_ne p z)
      (g := g ∘ p.map) d (g' := g) d (step_pos n), panel_det,
    abs_of_nonneg (sq_nonneg _), mul_comm]
  intro v
  rw [(p.hasFDerivAt z).fderiv, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, norm_smul, Real.norm_eq_abs, p.abs_scale]; rfl

theorem Pan.of_prerequisites [CuspComparison.{u}] : Pan.{u} where
  area _ := panel_area _
  energy hg _ hf n := (Finset.sum_congr rfl fun p _ => (panel_energy hg _ p).symm).trans
    (Panel.integral_eq_sum (CuspComparison.dir hg hf) n).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
