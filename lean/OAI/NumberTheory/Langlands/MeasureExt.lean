module

public import OAI.Analysis.Langlands.AngularSchwartzTransform
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Regular
import OAI.Analysis.Langlands.SchwartzDensity

/-!
# Extensionality for measures by testing on smooth functions

In particular, a temperate measure on the line is determined by tests with compact
Fourier support.
-/

public section

open OAI.Analysis.Langlands

open MeasureTheory
open Set Filter SchwartzMap
open scoped ContDiff Topology

namespace OAI.NumberTheory.Langlands.MeasureTheory.Measure
open _root_.MeasureTheory.Measure
open Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Analysis.Langlands

lemma le_of_integral_contDiff {μ ν : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → 0 ≤ f →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν := by
  apply le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun U hs => le_iInf fun hU => (measure_mono hs).trans ?_
  obtain ⟨f, hf, hfd, hfb⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have b x : 0 ≤ f x ∧ f x ≤ 1 := hfb ⟨x, rfl⟩
  let g (n : ℕ) (x : E) := schwartzCutoff n x * (1 - (1 - f x)^n)
  have gd n : ContDiff ℝ ∞ (g n) := (schwartzCutoff_contDiff n).mul
    (contDiff_const.sub ((contDiff_const.sub hfd).pow n))
  have gk n : HasCompactSupport (g n) := (schwartzCutoff_hasCompactSupport n).mul_right
  have nn n : 0 ≤ g n := fun x => mul_nonneg (schwartzCutoff_nonneg n x)
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (b x).2) (sub_le_self _ (b x).1)))
  rw [← setLIntegral_one, ← lintegral_indicator hU.measurableSet]
  refine le_trans ?_ (le_trans (lintegral_liminf_le (μ := μ) (u := atTop) fun n =>
    (gd n).continuous.measurable.ennreal_ofReal) ?_)
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · have hx' : f x ≠ 0 := by rwa [← hf] at hx
      have pos := lt_of_le_of_ne (b x).1 hx'.symm
      have ht : Tendsto (fun n => g n x) atTop (𝓝 1) := by
        simpa using (tendsto_nhds_of_eventually_eq (schwartzCutoff_eventually x)).mul
          (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (b x).2)
              (sub_lt_self _ pos)))
      dsimp only
      rw [(ENNReal.tendsto_ofReal ht).liminf_eq, indicator_of_mem hx, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]
      exact zero_le
  · refine liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((gd n).continuous.integrable_of_hasCompactSupport (gk n)) (Eventually.of_forall (nn n))]
    refine (ENNReal.ofReal_le_ofReal (h _ (gd n) (gk n) (nn n))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal
      ((gd n).continuous.integrable_of_hasCompactSupport (gk n)) (Eventually.of_forall (nn n)),
      ← setLIntegral_one, ← lintegral_indicator hU.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, ENNReal.ofReal_le_one]
      exact (mul_le_of_le_one_right (schwartzCutoff_nonneg n x) (sub_le_self _
        (pow_nonneg (sub_nonneg.mpr (b x).2) n))).trans (schwartzCutoff_le_one n x)
    · have hx' : f x = 0 := by simpa [← hf] using hx
      simp [g, hx']

lemma ext_of_integral_contDiff {μ ν : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν :=
  le_antisymm (le_of_integral_contDiff fun _ d k _ => (h _ d k).le)
    (le_of_integral_contDiff fun _ d k _ => (h _ d k).ge)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma isLocallyFiniteMeasure_of_hasTemperateGrowth (μ : Measure E)
    [μ.HasTemperateGrowth] : IsLocallyFiniteMeasure μ := by
  obtain ⟨n, hn⟩ := HasTemperateGrowth.exists_integrable (μ := μ)
  let f (x : E) := (1 + ‖x‖) ^ (-(n : ℝ))
  have hf : Continuous f := (continuous_const.add continuous_norm).rpow_const
    fun x => Or.inl (show 1 + ‖x‖ ≠ 0 by positivity)
  constructor
  intro x
  obtain ⟨ε, hε, he⟩ := exists_between (show 0 < f x by unfold f; positivity)
  exact ⟨_, hf.continuousAt (Ici_mem_nhds he), hn.measure_ge_lt_top hε⟩

lemma ext_of_integral_schwartz {μ ν : Measure E} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (h : ∀ f : 𝓢(E, ℂ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have := μ.isLocallyFiniteMeasure_of_hasTemperateGrowth
  have := ν.isLocallyFiniteMeasure_of_hasTemperateGrowth
  refine ext_of_integral_contDiff fun f fd fk => ?_
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact h ((fk.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp fd))

lemma ext_of_integral_angFT {μ ν : Measure ℝ} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (h : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ t, angFT f t ∂μ = ∫ t, angFT f t ∂ν) :
    μ = ν := by
  apply ext_of_integral_schwartz
  intro g
  obtain ⟨f, rfl⟩ := angFTEquiv.surjective g
  let e (v : Measure ℝ) [v.HasTemperateGrowth] : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    (integralCLM ℂ v).comp angFTCLM
  change e μ f = e ν f
  apply closure_minimal (t := {f | e μ f = e ν f}) ?_
    (isClosed_eq (e μ).continuous (e ν).continuous) (dense_hasCompactSupport f)
  exact fun f hf => h f (f.smooth _) hf

end OAI.NumberTheory.Langlands.MeasureTheory.Measure

lemma OAI.NumberTheory.Langlands.integrable_angFT_of_hasCompactSupport {μ : Measure ℝ} [μ.HasTemperateGrowth]
    {f : ℝ → ℂ} (hd : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (angFT f) μ :=
  (angFTCLM (hk.toSchwartzMap hd)).integrable

