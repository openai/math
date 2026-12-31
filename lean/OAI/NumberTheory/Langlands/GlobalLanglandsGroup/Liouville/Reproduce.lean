module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.Growth

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Low-pass reproduction from singleton-frequency support. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {d : ℕ}

/-- Reproducing at every scale. -/
@[expose] def Reproduces (k : 𝓢(E, ℂ)) (f : E → ℂ) : Prop :=
  ∀ t, ∀ R : ℝ, 0 < R → ∫ x, f (t + R • x) * k x = f t

private structure Cut (φ : 𝓢(E, ℂ)) : Prop where
  compact : HasCompactSupport φ
  one : ⇑φ =ᶠ[𝓝 0] 1

private lemma Cut.area {φ : 𝓢(E, ℂ)} (h : Cut φ) :
    ∫ x, 𝓕 φ x = 1 := by
  have : 𝓕⁻ (𝓕 φ) 0 = 1 := by
    rw [FourierPair.fourierInv_fourier_eq]
    exact h.one.self_of_nhds
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at this
  simpa using this

private lemma pair_eq (hf : Growth f d) (hf' : Focus f) (t : E)
    {φ ψ : 𝓢(E, ℂ)} (hφ : Cut φ) (hψ : Cut ψ) :
    hf.pair t φ = hf.pair t ψ := by
  rw [← sub_eq_zero, ← map_sub, Growth.pair_apply]
  apply hf'
  · exact hφ.compact.sub hψ.compact
  · filter_upwards [hφ.one, hψ.one] with x hx hx'
    rw [sub_apply, hx, hx', sub_self]; rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_cut : ∃ φ : 𝓢(E, ℂ), Cut φ := by
  let b : ContDiffBump (0 : E) := default
  have hc := b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), hc, ?_⟩
  filter_upwards [b.eventuallyEq_one] with x hx
  change ((b x : ℝ) : ℂ) = 1
  simp [hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma Cut.dilate {φ : 𝓢(E, ℂ)} (h : Cut φ) (R : ℝ) (hR : 0 < R) :
    ∃ ψ : 𝓢(E, ℂ), Cut ψ ∧ ∀ x, ψ x = φ (R • x) := by
  have hc : HasCompactSupport (fun x ↦ φ (R • x)) :=
    h.compact.comp_homeomorph (Homeomorph.smulOfNeZero _ hR.ne')
  refine ⟨hc.toSchwartzMap ((φ.smooth _).comp (contDiff_const.smul contDiff_id)),
    ⟨hc, ?_⟩, fun _ ↦ rfl⟩
  have ht : Tendsto (R • · : E → E) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul R).tendsto (0 : E)
  exact h.one.comp_tendsto ht

private lemma pair_scale (hf : Growth f d) (hf' : Focus f) (t : E)
    {φ : 𝓢(E, ℂ)} (hφ : Cut φ) (R : ℝ) (hR : 0 < R) :
    ∫ x, f (t + R • x) * 𝓕 φ x = hf.pair t φ := by
  obtain ⟨ψ,hψ,h⟩ := hφ.dilate R hR
  rw [pair_eq hf hf' t hφ hψ, Growth.pair_apply]
  let A := |(R ^ Module.finrank ℝ E)⁻¹|
  have hA : A ≠ 0 := by unfold A; positivity
  have fourier (x : E) : 𝓕 ψ (R • x) = A • 𝓕 φ x := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    simpa only [h, real_inner_smul_left, real_inner_smul_right] using
      volume.integral_comp_smul (fun y ↦ 𝐞 (- inner ℝ y x) • φ y) R
  apply smul_right_injective ℂ hA
  calc
    _ = ∫ x, f (t + R • x) * 𝓕 ψ (R • x) := by
      simp only [fourier, mul_smul_comm, integral_smul]
    _ = _ := volume.integral_comp_smul (fun x ↦ f (t + x) * 𝓕 ψ x) R

lemma Focus.reproduces (h : Focus f) (hf : Growth f d) :
    ∃ k, Reproduces k f := by
  obtain ⟨φ,hφ⟩ := exists_cut (E := E)
  refine ⟨𝓕 φ, fun t R hR ↦ (pair_scale hf h t hφ R hR).trans ?_⟩
  have hl := hf.limit t (𝓕 φ)
  rw [hφ.area, mul_one] at hl
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (hl.mono_left (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (pair_scale hf h t hφ r hr).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville
