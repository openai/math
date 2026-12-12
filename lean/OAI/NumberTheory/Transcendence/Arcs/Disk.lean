module

public import OAI.NumberTheory.Transcendence.Shared.SL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! # A stationary walk on the disk

The sphere step distribution via a single angular parameter.
The radius in disk coordinates is `3/5`; angular dependence is positive.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open SL2 Filter MeasureTheory Set
open scoped Real ENNReal ComplexConjugate

def diskStep (θ : ℝ) : G :=
  rot (θ/2) * geo 1 * rot (-(θ/2))

def angleProb : Measure ℝ :=
  ENNReal.ofReal (2*π)⁻¹ • volume.restrict (Ioc 0 (2*π))

def diskProb : Measure G := angleProb.map diskStep

def DiskStationary {X : Type*} [MeasurableSpace X] [MulAction G X] (μ : Measure X) : Prop :=
  (diskProb.prod μ).map (fun z ↦ z.1 • z.2) = μ

@[fun_prop] lemma continuous_diskStep : Continuous diskStep := by
  unfold diskStep
  fun_prop

@[simp] lemma stretch_diskStep (θ : ℝ) : stretch (diskStep θ) = 2 := by
  simp [diskStep, stretch_geo]

lemma diskStep_mul_rot (θ t : ℝ) :
    diskStep θ * rot t = rot t * diskStep (θ - 2*t) := by
  unfold diskStep
  rw [mul_assoc _ (rot (-(θ / 2))), ← rot_add, ← mul_assoc (rot t), ← mul_assoc (rot t),
    ← rot_add]
  rw [show -(θ / 2) + t = - ((θ - 2*t)/2) by ring, show t + (θ - 2*t)/2 = θ/2 by ring]

private lemma act_geo_one (z : ℂ) :
    act (geo 1) z = 5/4*z + 3/4*conj z := by
  apply Complex.ext <;> simp [re_act, im_act] <;> ring

lemma act_diskStep (θ : ℝ) (z : ℂ) :
    act (diskStep θ) z = 5/4*z + 3/4*Complex.exp (θ * Complex.I)*conj z := by
  rw [diskStep, act_mul_apply, act_mul_apply, act_rot, act_geo_one, act_rot,
    mul_add, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  set a := Complex.exp ((θ/2:ℝ) * Complex.I)
  set b := Complex.exp ((-(θ/2):ℝ) * Complex.I)
  have h₁ : a*b=1 := by
    unfold a b; rw [← Complex.exp_add]; push_cast; ring_nf; simp
  set c := Complex.exp ((-(θ/2):ℝ) * -Complex.I)
  have h₂ : a*c=Complex.exp (θ*Complex.I) := by
    unfold a c; rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination 5/4*z*h₁ + 3/4*conj z*h₂

instance : IsProbabilityMeasure angleProb where
  measure_univ := by
    rw [angleProb, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]

instance : IsProbabilityMeasure diskProb :=
  (Measure.isProbabilityMeasure_map_iff continuous_diskStep.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure angleProb)

private lemma act_inj {g h : G} (hgh : ∀ z, act g z = act h z) : g = h := by
  apply SL2.ext
  · simpa [re_act] using congrArg Complex.re (hgh 1)
  · simpa [re_act] using congrArg Complex.re (hgh Complex.I)
  · simpa [im_act] using congrArg Complex.im (hgh 1)
  · simpa [im_act] using congrArg Complex.im (hgh Complex.I)

lemma periodic_diskStep : Function.Periodic diskStep (2 * π) := by
  intro θ
  apply act_inj
  intro z
  rw [act_diskStep, act_diskStep]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma isCompact_diskStep : IsCompact (range diskStep) := by
  rw [← periodic_diskStep.image_Icc (by positivity) 0]
  exact isCompact_Icc.image continuous_diskStep

lemma ae_diskStep : ∀ᵐ g ∂diskProb, g ∈ range diskStep := by
  unfold diskProb
  rw [ae_map_iff (by fun_prop) (by exact isCompact_diskStep.measurableSet)]
  exact .of_forall mem_range_self

lemma ae_stretch_diskProb : ∀ᵐ g ∂diskProb, stretch g = 2 :=
  ae_diskStep.mono (by rintro g ⟨θ,rfl⟩; exact stretch_diskStep θ)

lemma integral_angleProb (f : ℝ → ℝ) :
    ∫ θ, f θ ∂angleProb = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2*π, f θ := by
  rw [angleProb, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul]

lemma integrable_angleProb_iff (f : ℝ → ℝ) :
    Integrable f angleProb ↔ IntervalIntegrable f volume 0 (2*π) := by
  rw [angleProb, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  rfl

lemma integral_shift_angleProb {f : ℝ → ℝ} (hf : Function.Periodic f (2*π)) (t : ℝ) :
    ∫ θ, f (θ+t) ∂angleProb = ∫ θ, f θ ∂angleProb := by
  rw [integral_angleProb, integral_angleProb, intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using congrArg ((2*π)⁻¹ * ·) (hf.intervalIntegral_add_eq t 0)

lemma integral_diskProb {f : G → ℝ} (hf : AEStronglyMeasurable f diskProb) :
    ∫ g, f g ∂diskProb = ∫ θ, f (diskStep θ) ∂angleProb :=
  integral_map (by fun_prop) hf

lemma integrable_diskProb_iff {f : G → ℝ} (hf : AEStronglyMeasurable f diskProb) :
    Integrable f diskProb ↔ Integrable (fun θ => f (diskStep θ)) angleProb :=
  integrable_map_measure hf (by fun_prop)

lemma integrable_diskProb {f : G → ℝ} (hf : Continuous f) : Integrable f diskProb := by
  rw [integrable_diskProb_iff (by fun_prop), integrable_angleProb_iff]
  exact (hf.comp continuous_diskStep).intervalIntegrable _ _

lemma diskProb_circle {f : G → ℝ} (hf : AEStronglyMeasurable f diskProb)
    (F : ℂ → ℝ) (c : ℂ) (r : ℝ) (h : ∀ θ, f (diskStep θ) = F (circleMap c r θ)) :
    (Integrable f diskProb ↔ CircleIntegrable F c r) ∧
    (∫ g, f g ∂diskProb) = Real.circleAverage F c r := by
  rw [integrable_diskProb_iff hf, integrable_angleProb_iff, integral_diskProb hf, integral_angleProb]
  simp_rw [h]
  exact ⟨Iff.rfl, rfl⟩

lemma ae_diskProb_iff {p : G → Prop} (hp : MeasurableSet {g | p g}) :
    (∀ᵐ g ∂diskProb, p g) ↔ ∀ᵐ θ ∂angleProb, p (diskStep θ) :=
  ae_map_iff (by fun_prop) hp

lemma ae_angleProb_iff {p : ℝ → Prop} :
    (∀ᵐ θ ∂angleProb, p θ) ↔ ∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)), p θ := by
  rw [ae_iff, angleProb, Measure.smul_apply, smul_eq_mul,
    mul_eq_zero_iff_left (by positivity), ae_iff]

namespace DiskStationary

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MulAction G X] [MulAction G Y] [MeasurableSMul₂ G X] [MeasurableSMul₂ G Y]
  {μ : Measure X}

lemma measurePreserving (h : DiskStationary μ) :
    MeasurePreserving (fun z => z.1 • z.2) (diskProb.prod μ) μ :=
  ⟨by fun_prop, h⟩

lemma integrable_comp (h : DiskStationary μ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun z => f (z.1 • z.2)) (diskProb.prod μ) :=
  (h.measurePreserving.integrable_comp hf.aestronglyMeasurable).2 hf

variable [SFinite μ]

lemma map (h : DiskStationary μ) {f : X → Y} (hf : Measurable f)
    (he : ∀ (g : G) x, f (g • x) = g • f x) : DiskStationary (μ.map f) := by
  unfold DiskStationary
  rw [← Measure.map_id (μ := diskProb), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop)]
  change (diskProb.prod μ).map (fun z => z.1 • f z.2) = _
  simp_rw [← he]
  change Measure.map (f ∘ fun z => z.1 • z.2) (diskProb.prod μ) = _
  rw [← Measure.map_map hf (by fun_prop)]
  rw [h.measurePreserving.map_eq]

lemma integral (h : DiskStationary μ) {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, ∫ g, f (g • x) ∂diskProb ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_prod_symm _ (h.integrable_comp hf),
    ← integral_map (by fun_prop) _, h.measurePreserving.map_eq]
  rw [h.measurePreserving.map_eq]
  exact hf.aestronglyMeasurable

lemma map_swap (h : DiskStationary μ) :
    (μ.prod diskProb).map (fun z => z.2 • z.1) = μ := by
  have hh := h.measurePreserving.map_eq
  rw [← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap] at hh
  exact hh

lemma ae (h : DiskStationary μ) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ g ∂diskProb, p (g • x) := by
  rw [← h.map_swap] at hp
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) hp)

lemma ae_iff (h : DiskStationary μ) {p : X → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ x ∂μ, ∀ᵐ g ∂diskProb, p (g • x) := by
  nth_rw 1 [← h.map_swap]
  rw [ae_map_iff (by fun_prop) hp]
  exact Measure.ae_prod_iff_ae_ae (hp.preimage (show Measurable (fun z : X × G => z.2 • z.1) by
    fun_prop))

end DiskStationary

end OAI.NumberTheory.Transcendence.Arcs
