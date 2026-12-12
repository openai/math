module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureDensities
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets

/-!
# The dye of a cost changes naturally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff
universe u

variable [CuspComparison.{u}] [Scale.{u,u}] [Sway.{u}]
    {X : Type u} [MetricSpace X] {B : Form X}

lemma change_flats (h : B.Local)
    {s t : Set ℂ} (hs : IsOpen s) (ht : IsOpen t)
    {f k : ℂ → X} (hf : LocallyLipschitzOn s f) (hk : LocallyLipschitzOn t k)
    {e : ℂ → ℂ} (hm : MapsTo e s t)
    (he : ∀ z ∈ s, AnalyticAt ℂ e z) (hd : ∀ z ∈ s, deriv e z ≠ 0)
    {g : X → X} (hg : Isometry g) (hb : B.MapsTo B g)
    (ha : EqOn (g ∘ f) (k ∘ e) s) :
    ∀ᵐ z ∂volume.restrict s, B.cost f z = ‖deriv e z‖ ^ 2 * B.cost k (e z) := by
  have cd (z) (hz : z ∈ s) : ContDiffAt ℝ ∞ e z :=
    (he z hz).contDiffAt.restrict_scalars ℝ
  have det (z) (hz : z ∈ s) :=
    Arcs.Surface.det_of_hasDeriv (he z hz).differentiableAt.hasDerivAt

  have nd (z) (hz : z ∈ s) : (fderiv ℝ e z).det ≠ 0 := by
    rw [det _ hz]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hd z hz))
  filter_upwards [ae_restrict_mem hs.measurableSet, hb hs hf,
    h.natural hs ht hm (fun z hz => (cd z hz).contDiffWithinAt) nd hk ha] with z hz h₁ h₂
  rw [Form.cost,Form.cost,mul_add, ← h₁,h₂,det _ hz,mul_comm (B.beta _ _)]
  congr 1
  have step : dirichlet (fun _ => 1) (g ∘ f) z = dirichlet (fun _ => 1) (k ∘ e) z := by
    rw [dirichlet, dirichlet,CuspComparison.germ (ha.eventuallyEq_of_mem (hs.mem_nhds hz))]
  have det1 : (1 : Op).det ≠ 0 := by
    change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  rw [Scale.dir (draws_one hg) _ f,one_pow,one_mul, step,
    Sway.dir k ((cd z hz).of_le (by simp)) (nd z hz) (g' := fun _ => 1)
      det1 det1 (norm_pos_iff.mpr (hd z hz)),
    det _ hz,abs_of_nonneg (sq_nonneg _),mul_comm]
  intro v
  rw [((he z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

lemma change_flat_dye (h : B.Local)
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    (e : T ≃ₜ T) (he : Hol e) {f : T → X} (hf : Lip f)
    {g : X → X} (hg : Isometry g) (hb : B.MapsTo B g)
    (ha : ∀ x, f (e x) = g (f x)) :
    let D : Dye T := fun c z => ENNReal.ofReal (B.cost (f ∘ c) z)
    D.Change e D := by
  intro _ c d
  let s := c.source ∩ (e ∘ c) ⁻¹' d.target
  let E := c.toOpenPartialHomeomorph.trans
    (e.toOpenPartialHomeomorph.trans d.toOpenPartialHomeomorph.symm)
  have eq : E.source = s := by ext; simp [E,s]
  have hs := eq ▸ E.open_source
  have hol (z) (hz : z ∈ s) : AnalyticAt ℂ (d.symm ∘ e ∘ c) z :=
    c.analytic d hz.1 (he _) hz.2
  have ne (z) (hz : z ∈ s) : deriv (d.symm ∘ e ∘ c) z ≠ 0 :=
    Arcs.Surface.Riemann.deriv_ne (e := E) (eq.symm ▸ hz) (hol z hz)
  have H := change_flats h hs d.open_source ((hf c).mono inter_subset_left) (hf d)
    (fun _ hz => d.map_target hz.2) hol ne hg hb
    (fun _ hz => ((congrArg f (d.right_inv hz.2)).trans (ha _)).symm)
  filter_upwards [H] with z hz
  exact (congrArg ENNReal.ofReal hz).trans (ENNReal.ofReal_mul (sq_nonneg _))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
