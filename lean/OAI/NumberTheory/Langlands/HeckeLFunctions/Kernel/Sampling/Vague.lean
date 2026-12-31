module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.FullBand
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Sandwich
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Done

/-!
# Uniform density

Paper 3, nuclear criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal

variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

/-- Spectral sampling laws including translated-interval estimates. -/
structure Strong (w : ι → ℝ → ℝ≥0) (ν : ι → Measure ℝ) : Prop where
  moderate : Moderate w
  sampling : FullComparison w ν
  smooth (φ : SchwartzMap ℝ ℂ) (hφ : HasCompactSupport (𝓕 (φ : ℝ → ℂ))) :
    Integrable (φ : ℝ → ℂ) ∧ ∃ C : ℝ, ∀ i t, Integrable (fun u ↦ φ (u-t)) (ν i) ∧
      ‖(∫ u, φ (u-t) ∂(ν i)) - (w i t : ℂ) * ∫ u, φ u‖ ≤ C
  box {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i t {s : Set ℝ}, Ioo (t+a) (t+b) ⊆ s → s ⊆ Icc (t+a) (t+b) →
      ν i s < ∞ ∧ |(ν i).real s - w i t * (b-a)| ≤ w i t * ε + C

private lemma Weak.smooth (h : Weak w ν) (φ : SchwartzMap ℝ ℂ)
    (hφ : HasCompactSupport (𝓕 (φ : ℝ → ℂ))) :
    Integrable (φ : ℝ → ℂ) ∧ ∃ C : ℝ, ∀ i t, Integrable (fun u ↦ φ (u-t)) (ν i) ∧
      ‖(∫ u, φ (u-t) ∂(ν i)) - (w i t : ℂ) * ∫ u, φ u‖ ≤ C := by
  let p := (𝓕⁻ φ : SchwartzMap ℝ ℂ)
  have hp : Test (p : ℝ → ℂ) := by
    refine ⟨p.smooth ⊤, ?_⟩
    exact hφ.comp_homeomorph (Homeomorph.neg ℝ)
  have F : 𝓕 (p : ℝ → ℂ) = (φ : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    simp [p]
  have eq : (∫ u, φ u) = p 0 := by simpa [F] using hp.invert 0
  obtain ⟨C, H⟩ := h.asympt hp.smooth hp.compact
  refine ⟨φ.integrable, C, fun i t ↦ ?_⟩
  rw [eq, ← F]
  exact ⟨h.int hp.smooth hp.compact i t, H i t⟩

private lemma Weak.cap (h : Weak w ν) {p : ℝ → ℂ} (hp : Test p) :
    ∃ C : ℝ, ∀ i t {f : ℝ → ℝ}, Integrable f (ν i) → (∀ x, f x ≤ (𝓕 p (x-t)).re) →
      (∫ x, f x ∂(ν i)) ≤ w i t * (p 0).re + C := by
  obtain ⟨C, H⟩ := h.asympt hp.smooth hp.compact
  refine ⟨C, fun i t f hf h' ↦ ?_⟩
  have hi := h.int hp.smooth hp.compact i t
  apply le_trans (integral_mono hf hi.re h')
  rw [integral_re hi, add_comm, ← sub_le_iff_le_add]
  simpa using le_trans (Complex.re_le_norm _) (H i t)

variable {a b ε : ℝ}

private lemma Weak.more (h : Weak w ν) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i t, (ν i).real (Icc (t+a) (t+b)) ≤ w i t * (b-a+ε) + C := by
  obtain ⟨p, hp, hf, pc⟩ := majorant_Icc hab hε
  obtain ⟨C, H⟩ := h.cap hp
  refine ⟨C, fun i t ↦ ?_⟩
  have := h.locally i
  specialize H i t ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := (1:ℝ)) (isCompact_Icc (a := t+a) (b := t+b)).measure_ne_top))
  specialize H (fun x ↦ by
    apply le_trans _ (hf (x-t))
    simp [Set.indicator, le_sub_iff_add_le', add_comm b])
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left pc (by positivity)) _)

private lemma Weak.less (h : Weak w ν) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i t, -(ν i).real (Ioo (t+a) (t+b)) ≤ w i t * (a-b+ε) + C := by
  obtain ⟨p, hp, hf, pc⟩ := majorant_neg_Ioo hab hε
  obtain ⟨C, H⟩ := h.cap hp
  refine ⟨C, fun i t ↦ ?_⟩
  have := h.locally i
  have hn : ν i (Ioo (t+a) (t+b)) ≠ ∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Ioo_subset_Icc_self)
  specialize H i t (((integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (C := (1:ℝ)) hn)).neg)
  specialize H (fun x ↦ by
    apply le_trans _ (hf (x-t))
    simp [Set.indicator, lt_sub_iff_add_lt', sub_lt_iff_lt_add'])
  simp only [Pi.neg_apply] at H
  rw [integral_neg, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left pc (by positivity)) _)

theorem Weak.strong (h : Weak w ν) (hw : Moderate w) : Strong w ν where
  moderate := hw
  sampling := (theorem_proof _ w ν hw h).full hw.meas
  smooth := h.smooth
  box {a b ε} hab hε := by
    obtain ⟨C, g⟩ := h.more hab hε
    obtain ⟨D, k⟩ := h.less hab hε
    refine ⟨max C D, fun i t s hl hr ↦ ?_⟩
    have := h.locally i
    have hc := (isCompact_Icc (a := t+a) (b := t+b)).measure_lt_top (μ := ν i)
    have fin := (measure_mono hr).trans_lt hc
    have pl := (ENNReal.toReal_mono fin.ne (measure_mono hl))
    have pr := (ENNReal.toReal_mono hc.ne (measure_mono hr))
    refine ⟨fin, abs_le.mpr ?_⟩
    specialize g i t
    specialize k i t
    unfold Measure.real at *
    constructor
    · linarith [le_max_right C D]
    · linarith [le_max_left C D]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling
