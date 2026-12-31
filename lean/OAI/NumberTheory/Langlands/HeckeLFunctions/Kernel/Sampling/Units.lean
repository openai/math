module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Actual
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sampling conventions

Native angular frequency units, and real target variant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open _root_.MeasureTheory Set
open scoped NNReal ENNReal FourierTransform ContDiff

variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

private lemma Strong.bound (h : Strong w ν) {p : ℝ → ℂ} (t : Test p) :
    ∃ C : ℝ, ∀ i x, Integrable (fun u => 𝓕 p (u-x)) (ν i) ∧
      ‖(∫ u, 𝓕 p (u-x) ∂ν i) - (w i x : ℂ) * p 0‖ ≤ C := by
  let f := t.compact.toSchwartzMap t.smooth
  let g := 𝓕 f
  have s : HasCompactSupport (𝓕 (g : ℝ → ℂ)) := by
    have r : HasCompactSupport (𝓕⁻ (g : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourierInv_coe]
      simpa [g] using (show HasCompactSupport (f : ℝ → ℂ) from t.compact)
    simpa [Function.comp_def,Real.fourierInv_eq_fourier_neg] using
      r.comp_homeomorph (Homeomorph.neg ℝ)
  obtain ⟨C,b⟩ := (h.smooth g s).2
  have e : (∫ u, g u) = p 0 := by
    change (∫ u, 𝓕 p u) = _
    simpa using t.invert 0
  simp_rw [e] at b
  exact ⟨C,b⟩

private lemma speed {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun y => f (a⁻¹*y)) x = |a| • 𝓕 f (a*x) := by
  rw [Real.fourier_real_eq,Real.fourier_real_eq,
    ← Measure.integral_comp_inv_mul_left]
  congr 1
  funext y
  rw [show a⁻¹ * y * (a*x) = y*x by field_simp]

private lemma Moderate.speed (m : Moderate w) {a : ℝ} (ha : a ≠ 0) :
    Moderate (fun i u => w i (a⁻¹*u)) where
  meas i := (m.meas i).comp (by fun_prop)
  one_le i t := m.one_le i _
  growth := by
    obtain ⟨C,h⟩ := m.growth
    refine ⟨C * (1+‖a⁻¹‖₊),fun i t u => (h i _ (a⁻¹ * u)).trans ?_⟩
    rw [← mul_sub,nnnorm_mul, mul_assoc C (1 + ‖a⁻¹‖₊)]
    gcongr
    rw [add_mul,one_mul,mul_add]
    gcongr <;> simp
  diameter M := by
    obtain ⟨R,h⟩ := m.diameter M
    refine ⟨|a| * R,fun i t u p q => ?_⟩
    have d := h i _ _ p q
    rw [← mul_sub,abs_mul,abs_inv] at d
    exact (inv_mul_le_iff₀ (abs_pos.mpr ha)).mp d

private lemma Strong.locally (h : Strong w ν) (i) : IsLocallyFiniteMeasure (ν i) := by
  obtain ⟨_,v⟩ := h.box (a := -1) (b := 1) (by norm_num) one_pos
  exact ⟨fun t => ⟨_, Icc_mem_nhds (by linarith) (by linarith),
    (v i t Ioo_subset_Icc_self subset_rfl).1⟩⟩

lemma Strong.change (h : Strong w ν) {a : ℝ} (ha : a ≠ 0) :
    Strong (fun i x => w i (a⁻¹*x)) (fun i => ‖a‖₊ • (ν i).map (a * ·)) := by
  refine Weak.strong ?_ (h.moderate.speed ha)
  let e := Homeomorph.mulLeft₀ a ha
  have p {f : ℝ → ℂ} (t : Test f) :
      ∃ C : ℝ, ∀ i x, Integrable (fun u => 𝓕 f (u-x)) (‖a‖₊ • (ν i).map e) ∧
        ‖(∫ u, 𝓕 f (u-x) ∂(‖a‖₊ • (ν i).map e)) - (w i (a⁻¹*x) : ℂ) * f 0‖ ≤ C := by
    have s : Test (fun y => f (a⁻¹*y)) :=
      ⟨t.smooth.comp (by fun_prop), t.compact.comp_homeomorph e.symm⟩
    obtain ⟨C,b⟩ := h.bound s
    refine ⟨C,fun i x => ?_⟩
    specialize b i (a⁻¹*x)
    simp_rw [speed ha,mul_sub,mul_inv_cancel_left₀ ha,mul_zero] at b
    constructor
    · apply Integrable.smul_measure_nnreal
      rw [e.measurableEmbedding.integrable_map_iff]
      exact (integrable_smul_iff (abs_pos.mpr ha).ne' _).mp b.1
    rw [integral_smul_nnreal_measure,e.measurableEmbedding.integral_map]
    rw [integral_smul] at b
    exact b.2
  refine ⟨?_, fun s t i x => ((p ⟨s,t⟩).choose_spec i x).1,
    fun s t => ⟨_,fun i x => ((p ⟨s,t⟩).choose_spec i x).2⟩⟩
  intro i
  have := h.locally i
  refine ⟨fun t => ?_⟩
  obtain ⟨s,sc,st⟩ := exists_compact_mem_nhds t
  refine ⟨s,st,?_⟩
  change (‖a‖₊ • (ν i).map e) s < ⊤
  rw [Measure.smul_apply, e.measurableEmbedding.map_apply, ENNReal.smul_def]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (e.isCompact_preimage.mpr sc).measure_lt_top

open FundamentalCurve Nuc
open Real (pi)
open scoped Real

/-- Frequency units as in §28. -/
lemma Actual.radians
    {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    {H : HilbRep (TimeGroup K)} (h : Actual H) :
    Strong (fun (ρ : UDual K) τ => weight ρ (warp.symm τ))
      (fun ρ => ((2*π).toNNReal / (ρ.dim : ℝ≥0)) • Wave.freq ρ) := by
  have hp : -(2*π) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hn : ‖-(2*π)‖₊ = (2*π).toNNReal := by
    ext
    rw [coe_nnnorm, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.coe_toNNReal _ (by positivity)]
  convert! h.laws.change hp using 1
  funext ρ
  change _ = ‖-(2*π)‖₊ • (samples ρ).map warp
  rw [samples, Measure.map_smul _ warp.measurable.aemeasurable, hn, Measure.map_map warp.measurable warp.symm.measurable,
    smul_smul]
  simp [div_eq_mul_inv]

lemma warp_volume :
    Measure.map warp volume = ENNReal.ofReal (2*π)⁻¹ • volume := by
  change Measure.map (fun x => -(2 * π) * x) volume = _
  rw [Real.map_volume_mul_left (neg_ne_zero.mpr (by positivity : 2*π ≠ 0))]
  rw [inv_neg,abs_neg,abs_of_pos (by positivity)]

section Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def castEval (x : E) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ _ x)

private def castI : E →ₗᵢ[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] ℂ) where
  toFun := castEval
  map_add' x y := by ext; simp [castEval]
  map_smul' c x := by ext; simp [castEval]
  norm_map' x := by
    apply le_antisymm
    · refine (castEval x).opNorm_le_bound (norm_nonneg _) fun l => ?_
      change ‖(l x : ℂ)‖ ≤ _
      rw [Complex.norm_real,mul_comm]
      exact l.le_opNorm x
    · obtain ⟨g,hg,e⟩ := exists_dual_vector'' ℝ x
      have l := (castEval x).le_opNorm g
      change ‖(g x : ℂ)‖ ≤ _ at l
      grw [Complex.norm_real,e,hg] at l
      simpa using l

private lemma band_cast {T : ℝ} {f : ℝ → E}
    (c : Continuous f) (b : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (h : ∀ g : E →L[ℝ] ℝ, BandLimited T (fun x => (g (f x) : ℂ))) :
    BandLimited T (fun x => castI (f x)) := by
  have c' : Continuous (fun x => castI (f x)) := castI.continuous.comp c
  have b' : ∃ C, ∀ x, ‖castI (f x)‖ ≤ C := by simpa only [LinearIsometry.norm_map] using b
  refine ⟨c',b', ?_⟩
  intro p s d
  refine ContinuousLinearMap.ext fun g => ?_
  let L : ((E →L[ℝ] ℝ) →L[ℝ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun p => p g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (ContinuousLinearMap.apply ℝ ℂ g).continuous }
  change L (∫ u, 𝓕 p u • castI (f u)) = 0
  refine (L.integral_comp_comm (𝕜 := ℂ) (Fₗ := ℂ)
    (bandLimited_integrable (f := fun x => castI (f x)) c' b' s)).symm.trans ?_
  exact (h g).eq_zero s d

end Real

theorem FullComparison.real (h : FullComparison w ν) (T : ℝ) :
    ∃ C D : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E},
      Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
      (∀ g : E →L[ℝ] ℝ, BandLimited T (fun x => (g (f x) : ℂ))) →
      (∫⁻ u, ‖f u‖ₑ ∂(ν i)) ≤ C * weightNorm (w i) f ∧
      weightNorm (w i) f ≤ D * ∫⁻ u, ‖f u‖ₑ ∂(ν i) := by
  obtain ⟨C,D,b⟩ := h T
  refine ⟨C,D,?_⟩
  intro i E _ _ f c p g
  simpa only [weightNorm,LinearIsometry.enorm_map] using b i (band_cast c p g)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling
