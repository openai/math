module

import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.Schatten.TC
import OAI.NumberTheory.Langlands.TimeGroup.Test

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open TimeGroup _root_.MeasureTheory Set Filter Topology Schatten
open scoped ContDiff NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {V : HilbRep (TimeGroup K)}
  {f g : TimeGroup K → ℂ}
  {A : (TimeGroup K → ℂ) → V →L[ℂ] V}
  {T : ℝ}

section
omit [Group K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K]

variable {U W : Gauge K}

lemma Dom.mul (h : Dom W U) {m : TimeGroup K → ℂ} (hm : Continuous m) :
    Dom (fun f => W fun z => m z * f z) (fun f => U fun z => m z * f z) := by
  intro T; obtain ⟨c,hc⟩ := h T
  exact ⟨c,fun _ hf hT => hc _ (hf.mul hm) (hT.mul m)⟩

lemma Compare.mul (h : Compare W U) {m : TimeGroup K → ℂ} (hm : Continuous m) :
    Compare (fun f => W fun z => m z * f z) (fun f => U fun z => m z * f z) :=
  ⟨h.1.mul hm, h.2.mul hm⟩

lemma Dom.mono (h : Dom W U) {D : Gauge K} (h' : ∀ f, Test f → D f ≤ U f) : Dom W D :=
  h.trans (Dom.of_le h')

lemma Dom.const (h : Dom W U) (c : ℝ≥0∞) (hc : c < ⊤) : Dom W (fun f => c * U f) :=
  h.trans fun _ => ⟨c.toNNReal,fun _ _ _ => by rw [ENNReal.coe_toNNReal hc.ne]⟩


lemma Dom.mono_finite (h : Dom W U) {D : Gauge K}
    (h' : ∀ f, Test f → W f < ⊤ → D f ≤ U f) : Dom W D := by
  intro T; obtain ⟨c,hc⟩ := h T
  refine ⟨c+1,fun f hf hT => ?_⟩
  rcases eq_top_or_lt_top (W f) with ht|ht
  · rw [ht,ENNReal.mul_top (by positivity)]
    exact le_top
  refine (h' _ hf ht).trans ((hc _ hf hT).trans ?_)
  gcongr; simp

end

namespace Criterion

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] in
lemma twist {W : Gauge K} (h : Criterion V A W) {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hne : ∀ t, m t ≠ 0) :
    Compare W (fun f => W fun z => m z.1.toAdd * f z) := by
  refine ⟨h.mul hm,?_⟩
  have hc : Continuous (fun z : TimeGroup K => m z.1.toAdd) :=
    hm.continuous.comp (by fun_prop)
  have H := (h.mul (hm.inv hne)).mul hc
  simp only [Pi.inv_apply,inv_mul_cancel_left₀ (hne _)] at H
  exact H

variable {W : Gauge K}

omit [SecondCountableTopology K]

omit [T2Space K] in

lemma injective (h : Criterion V A W) (ha : Average V A)
    (hf : Test f) (hg : Test g) (e : A f = A g) : f = g := by
  apply sub_eq_zero.mp
  have z := h.compare.2.zero (hf.sub hg) (by rw [tc,ha.sub hf hg,e,sub_self,eTraceNorm_zero])
  funext x
  simpa [z] using h.eval (hf.sub hg) x


omit [Group K] [IsTopologicalGroup K] in
lemma mass_of_eval (h : ∀ f, Test f → ∀ z, ‖f z‖ₑ ≤ W f)
    {b : TimeGroup K → ℂ} (hb : Continuous b)
    (μ : Measure (TimeGroup K)) [IsFiniteMeasureOnCompacts μ] :
    Dom W (fun f => ∫⁻ z, ‖b z * f z‖ₑ ∂μ) := by
  intro T
  let B := (fun z : TimeGroup K => z.1.toAdd) ⁻¹' Icc (-T) T
  have hm : MeasurableSet B := (by fun_prop : Measurable fun z : TimeGroup K => z.1.toAdd)
    measurableSet_Icc
  have hc : IsCompact B := isProperMap_time.isCompact_preimage isCompact_Icc
  have hi : Integrable (B.indicator b) μ := integrable_indicator_iff hm |>.mpr
    (hb.continuousOn.integrableOn_compact hc)
  refine ⟨(∫⁻ z, ‖B.indicator b z‖ₑ ∂μ).toNNReal,fun f hf hT => ?_⟩
  rw [ENNReal.coe_toNNReal hi.2.ne,
    ← lintegral_mul_const _ (hb.measurable.indicator hm).enorm]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz, enorm_mul]
    gcongr
    exact h _ hf z
  · rw [hT z (lt_of_not_ge (fun h => hz (abs_le.mp h))),mul_zero,enorm_zero]
    exact zero_le

omit [IsTopologicalGroup K] in
lemma mass (h : Criterion V A W) {b : TimeGroup K → ℂ} (hb : Continuous b)
    (μ : Measure (TimeGroup K)) [IsFiniteMeasureOnCompacts μ] :
    Dom W (fun f => ∫⁻ z, ‖b z * f z‖ₑ ∂μ) :=
  mass_of_eval (fun _ => h.eval) hb μ

lemma moment (h : Criterion V A W) {b : TimeGroup K → ℂ} (hb : Continuous b) :
    Dom W (fun f => ‖∫ z, b z * f z ∂kappa K‖ₑ) :=
  (h.mass hb _).mono (fun _ _ => enorm_integral_le_lintegral_enorm _)

end Criterion


end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
