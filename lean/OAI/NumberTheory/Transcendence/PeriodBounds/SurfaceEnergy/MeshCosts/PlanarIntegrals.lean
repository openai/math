module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Local integrals in the plane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff

universe u

variable {X : Type u} [MetricSpace X] {B : Form X} {s : Set ℂ} {f : ℂ → X}

/-- Signed change of variables. -/
lemma total_change (h : B.Local) (hs : IsOpen s) {t} (ht : IsOpen t)
    (hf : LocallyLipschitzOn t f) {e : ℂ → ℂ} (he : ContDiffOn ℝ ∞ e s)
    (hm : MapsTo e s t)
    (hn : ∀ z ∈ s, (fderiv ℝ e z).det ≠ 0) {d : ℝ}
    (hd : ∀ z ∈ s, (fderiv ℝ e z).det = d * |(fderiv ℝ e z).det|)
    {w : Set ℂ} (hw : MeasurableSet w) (hw' : w ⊆ s) (hi : InjOn e w)
    {k} (hk : EqOn k (f ∘ e) s) :
    d * B.total f (e '' w) = B.total k w := by
  unfold Form.total
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hw
    (fun z hz => ((he.contDiffAt (hs.mem_nhds (hw' hz))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hw, ae_mono (Measure.restrict_mono hw' le_rfl)
    (h.natural hs ht hm he hn hf hk)] with z hz hze
  rw [hze,smul_eq_mul,mul_comm (B.beta _ _),← mul_assoc,← hd z (hw' hz)]

variable [CuspComparison.{u}]

lemma beta_margin (h : B.Local) (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s, |B.beta f z| ≤ dirichlet (fun _ => 1) f z := by
  filter_upwards [h.le hs hf] with z hz
  refine hz.trans (CuspComparison.le ?_ f)
  change (LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) ≠ 0
  rw [LinearMap.det_id]
  exact one_ne_zero

lemma cost_range (h : B.Local) (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ z ∂volume.restrict s, B.cost f z ∈ Icc 0 (2 * dirichlet (fun _ => 1) f z) := by
  filter_upwards [beta_margin h hs hf] with z hz
  rw [abs_le] at hz
  unfold Form.cost
  constructor <;> linarith

variable [Space X] [CompleteSpace X] [Nonempty X]

lemma beta_loc (h : B.Local) (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (B.beta f) s := by
  refine (locallyIntegrableOn_iff hs.isLocallyClosed).mpr fun _ ht hc => ?_
  have sub := Measure.restrict_mono ht (le_refl volume)
  refine ((CuspComparison.flat hs hf).integrableOn_compact_subset ht hc).integrable.mono'
    ((h.aemeasurable hs hf).aestronglyMeasurable.mono_measure sub) (ae_mono sub ?_)
  simpa only [Real.norm_eq_abs] using! beta_margin h hs hf

lemma cost_loc (h : B.Local) (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    LocallyIntegrableOn (B.cost f) s :=
  (CuspComparison.flat hs hf).add (beta_loc h hs hf)

lemma cost_int (h : B.Local) (hs : IsOpen s) (hf : LocallyLipschitzOn s f)
    {t} (ht : t ⊆ s) (hc : IsCompact t) :
    ∫ z in t, B.cost f z = energy (fun _ => 1) f t + B.total f t :=
  integral_add ((CuspComparison.flat hs hf).integrableOn_compact_subset ht hc)
    ((beta_loc h hs hf).integrableOn_compact_subset ht hc)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
