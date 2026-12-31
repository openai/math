module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Band
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Upper
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Distributional band limitation

Paper 3, nuclear criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

/-- Distributional Fourier transform supported in [-T, T]. -/
structure BandLimited (T : ℝ) (f : ℝ → E) : Prop where
  continuous : Continuous f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C
  eq_zero {h : ℝ → ℂ} : Test h → Disjoint (Icc (-T) T) (tsupport h) →
    (∫ u, 𝓕 h u • f u) = 0

variable {T : ℝ} {f : ℝ → E}

lemma bandLimited_integrable (hc : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    {h : ℝ → ℂ} (hh : Test h) :
    Integrable (fun u => 𝓕 h u • f u) := by
  obtain ⟨C, hC⟩ := hb
  refine (hh.int_fourier.norm.mul_const C).mono
    (((continuous_fourier hh.int).smul hc).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul]
  exact le_trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)) (le_abs_self _)

/-- Multiplication by a test transform gets us back to the elementary band notion:
Fourier transform of a continuous function supported in the (slightly wider) band. -/
lemma BandLimited.regularize [CompleteSpace E] (hf : BandLimited T f)
    {h : ℝ → ℂ} (hh : Test h) (hs : Inside 1 h) :
    Band (T+1) (fun u ↦ 𝓕 h u • f u) := by
  let g := fun u ↦ 𝓕 h u • f u
  have hi : Integrable g := bandLimited_integrable hf.continuous hf.bounded hh
  have hs' : Inside (T+1) (𝓕 g) := by
    intro t ht
    let H := fun x ↦ h (x + -t)
    have support : Function.support H ⊆ {x | |x + -t| ≤ 1} :=
      fun x hx ↦ le_of_not_gt (fun e ↦ hx (hs _ e))
    have K : IsCompact {x : ℝ | |x + -t| ≤ 1} := by
      simpa [Metric.closedBall, Real.dist_eq, sub_eq_add_neg] using isCompact_closedBall t 1
    have Ht : Test H := ⟨hh.smooth.comp (by fun_prop),
      HasCompactSupport.of_support_subset_isCompact K support⟩
    have hd : Disjoint (Icc (-T) T) (tsupport H) := by
      rw [disjoint_left]
      intro x hx hx'
      have : |x + -t| ≤ 1 := closure_minimal support K.isClosed hx'
      refine (not_lt_of_ge ((abs_sub_le t x 0).trans ?_)) (by simpa using ht)
      rw [abs_sub_comm, sub_zero, sub_eq_add_neg]
      linarith [abs_le.mpr hx]
    rw [fourier_eq, ← hf.eq_zero Ht hd]
    simp [g, H, fourier_translate, smul_smul, mul_comm t]
  refine ⟨𝓕⁻ g, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [show 𝓕⁻ g = fun x ↦ 𝓕 g (-x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact (continuous_fourier hi).comp continuous_neg
  · rw [Real.fourierInv_eq_fourier_neg]
    exact hs' _ (by simpa)
  · exact ((continuous_fourier hh.int).smul hf.continuous).fourier_fourierInv_eq hi
      (hs'.int (continuous_fourier hi))

lemma exists_mollifier :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 1 ∧ (∀ t, ‖g t‖ ≤ 1) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ h, Test h ∧ Inside 1 h ∧ 𝓕 h = fun t ↦ g (t/r) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let p (x) : ℂ := b.normed volume x
  have hp : Inside 1 p := by
    intro x hx
    have : x ∉ Function.support (b.normed volume) := by
      rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact not_lt_of_gt hx
    simp [p, Function.notMem_support.mp this]
  have ht : Test p := ⟨Complex.ofRealCLM.contDiff.comp b.contDiff_normed, hp.compact⟩
  refine ⟨𝓕 p, continuous_fourier ht.int, ?_, fun t ↦ (norm_fourier_le _ _).trans ?_, ?_⟩
  · simp [fourier_eq, p, integral_complex_ofReal, b.integral_normed]
  · simp [p, abs_of_nonneg (b.nonneg_normed _), b.integral_normed]
  intro r hr
  have hr' : 0 < r := by linarith
  have Hin : Inside 1 (fun x ↦ (r : ℂ) • p (r*x)) := by
    intro x hx
    dsimp only
    rw [hp, smul_zero]
    rw [abs_mul, abs_of_pos hr']
    exact hx.trans_le (le_mul_of_one_le_left (abs_nonneg x) hr)
  have c : ContDiff ℝ ∞ (fun x : ℝ ↦ p (r*x)) :=
    ht.smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ ↦ r * x) by fun_prop)
  have d : ContDiff ℝ ∞ (fun _ : ℝ ↦ (r : ℂ)) := contDiff_const
  refine ⟨fun x ↦ (r : ℂ) • p (r*x), ⟨d.smul c, Hin.compact⟩, Hin, ?_⟩
  funext t
  rw [fourier_const_smul (fun x ↦ p (r*x)), fourier_dilate p hr', Complex.coe_smul, smul_smul,
    mul_inv_cancel₀ hr'.ne', one_smul]

lemma BandLimited.approx [CompleteSpace E] (hf : BandLimited T f) :
    ∃ g : ℕ → ℝ → E, (∀ n, Band (T+1) (g n)) ∧ (∀ n t, ‖g n t‖ₑ ≤ ‖f t‖ₑ) ∧
      ∀ t, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)) := by
  obtain ⟨g, hg, ho, hh, hi⟩ := exists_mollifier
  refine ⟨fun n t ↦ g (t/(n+1)) • f t, fun n ↦ ?_, fun n t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨h, h₁, h₂, e⟩ := hi (n+1) (by simp)
    simpa [e] using hf.regularize h₁ h₂
  · rw [enorm_smul]
    apply mul_le_of_le_one_left'
    simpa using ENNReal.ofReal_le_ofReal (hh (t/(n+1)))
  · have h : Tendsto (fun n : ℕ ↦ t/(n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ho] using ((hg.tendsto 0).comp h).smul_const (f t)

/-- Uniform sampling equivalence on bounded continuous functions of bounded bandwidth. -/
def FullComparison (w : ι → ℝ → ℝ≥0) (ν : ι → Measure ℝ) : Prop :=
  ∀ T : ℝ, ∃ C D : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}, BandLimited T f →
    (∫⁻ u, ‖f u‖ₑ ∂(ν i)) ≤ C * weightNorm (w i) f ∧
    weightNorm (w i) f ≤ D * ∫⁻ u, ‖f u‖ₑ ∂(ν i)

private lemma fatou {p : ℕ → ℝ → ℝ≥0∞} {q : ℝ → ℝ≥0∞} {μ : Measure ℝ} {b : ℝ≥0∞}
    (hp : ∀ n, Measurable (p n)) (ht : ∀ t, Tendsto (fun n ↦ p n t) atTop (𝓝 (q t)))
    (hb : ∀ n, (∫⁻ t, p n t ∂μ) ≤ b) : (∫⁻ t, q t ∂μ) ≤ b := by
  calc
    _ = ∫⁻ t, liminf (fun n ↦ p n t) atTop ∂μ := by simp_rw [fun t ↦ (ht t).liminf_eq]
    _ ≤ _ := (lintegral_liminf_le hp).trans (liminf_le_of_frequently_le' (.of_forall hb))

lemma Comparison.full (h : Comparison w ν) (hw : ∀ i, Measurable (w i)) :
    FullComparison w ν := by
  intro T
  obtain ⟨C, c⟩ := h.upper (T+1)
  obtain ⟨D, d⟩ := h.lower (T+1)
  refine ⟨C, D, ?_⟩
  intro i V _ _ _ f hf
  obtain ⟨g, hg, b, k⟩ := hf.approx
  constructor
  · apply fatou (fun n ↦ (hg n).cont.enorm.measurable) (fun t ↦ (k t).enorm)
    intro n
    exact (c i (hg n)).trans (mul_le_mul' le_rfl (lintegral_mono fun t ↦ mul_le_mul' le_rfl (b n t)))
  · apply fatou (p := fun n t ↦ (w i t : ℝ≥0∞) * ‖g n t‖ₑ)
    · exact fun n ↦ (hw i).coe_nnreal_ennreal.mul (hg n).cont.enorm.measurable
    · intro t
      exact ENNReal.Tendsto.const_mul (k t).enorm (.inr (by simp))
    · exact fun n ↦ (d i (hg n)).trans (mul_le_mul' le_rfl (lintegral_mono (b n)))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling
