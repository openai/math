module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CoverCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityTransformation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PastingDensities
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Face formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

namespace Window
open Triangulation
open scoped ENNReal ContDiff

universe u

variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : T → S} {ι : Type} (w : Window q ι)
    {X : Type u} [MetricSpace X] {B : Form X} {f : T → X}

def ray (B : Form X) (f : T → X) (i : ι) (z : ℂ) : ℝ :=
  shine B (w.M.neg i) (w.g i) (f ∘ w.leg i) z

variable [Sway.{u}]

lemma ray_eq (h : B.Local) (hf : Lip f) (i : ι) :
    ∀ᵐ z ∂volume.restrict (w.e i).source, w.ray B f i z =
      |(fderiv ℝ (w.e i) z).det| * B.cost (f ∘ w.up i) (w.e i z) := by
  have beta := h.natural (g := (f ∘ w.up i) ∘ w.e i) (w.e i).open_source (w.up i).open_source (w.maps' i)
    (w.blue.smooth i) (fun z hz => (w.blue.det_pos i z hz).ne') (hf (w.up i))
    (fun _ _ => rfl)
  filter_upwards [ae_restrict_mem (w.e i).open_source.measurableSet,beta] with z hz ez
  have pos := w.blue.det_pos i z hz
  have idet : (1 : Op).det ≠ 0 := by
    change LinearMap.det (1 : Module.End ℝ ℂ) ≠ 0
    simp

  have dir := Sway.dir (f ∘ w.up i) (g := w.g i) (g' := fun _ => 1)
    (((w.blue.smooth i).contDiffAt ((w.e i).open_source.mem_nhds hz)).of_le (by simp))
    pos.ne' pos.ne' idet one_pos (fun v => (one_mul _).symm)
  rw [ray,show f ∘ w.leg i = (f ∘ w.up i) ∘ w.e i from rfl, shine,Form.cost,
    dir,ez,w.blue.neg i,abs_of_pos pos]
  simp only [Bool.false_eq_true, ↓reduceIte,one_mul]
  ring

variable [MeasurableSpace S]

lemma image_mass (h : B.Local) (hf : Lip f)
    {μ : Measure S} (hμ : HasPaste B.cost q f μ)
    (i) {t} (ht : MeasurableSet t) (ht' : t ⊆ patch) :
    μ (w.p i '' t) = ∫⁻ z in t, ENNReal.ofReal (w.ray B f i z) := by
  have sub := ht'.trans (w.blue.patch i)
  have src : w.e i '' t ⊆ (w.tile i).source :=
    image_subset_iff.mpr fun _ hz => w.blue.target i ((w.e i).map_source (sub hz))
  have p : w.p i = (q ∘ w.up i) ∘ w.e i := by rw [w.lift]; rfl
  have inj : InjOn (q ∘ w.up i) (w.e i '' t) := by
    rw [w.lift]; exact (w.tile i).injOn.mono src

  rw [p,image_comp, hμ _ _ (src.trans (w.sub i)) (SurfaceMetric.measurableSet_image _ ht sub) inj,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht (fun z hz =>
      (((w.blue.smooth i).contDiffAt
        ((w.e i).open_source.mem_nhds (sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      ((w.e i).injOn.mono sub)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (w.ray_eq h hf i)] with z hz
  rw [hz, ENNReal.ofReal_mul (abs_nonneg _)]

end Window

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
