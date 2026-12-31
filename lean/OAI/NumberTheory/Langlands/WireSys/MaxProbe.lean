module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Detecting maxima by all moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys


open MeasureTheory

theorem exists_le_of_moments {K : Type*} [MeasurableSpace K] [TopologicalSpace K]
    [CompactSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {f g : K → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ n : ℕ, (∫ x, (f x)^n ∂μ) = ∫ x, (g x)^n ∂μ) (x : K) :
    ∃ y, f x ≤ g y := by
  have : Nonempty K := ⟨x⟩
  obtain ⟨y,-,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cg.continuousOn
  use y
  by_contra! hlt
  obtain ⟨t,ht,hx⟩ := exists_between hlt
  have pos := lt_of_le_of_lt (hg y) ht
  let s := {z | t < f z}
  have ho : IsOpen s := isOpen_lt continuous_const cf
  have hp : 0 < μ.real s := ENNReal.toReal_pos (ho.measure_pos μ ⟨x,hx⟩).ne' (measure_ne_top μ s)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp ((div_lt_one pos).mpr ht)
  rw [div_pow, div_lt_iff₀ (pow_pos pos n)] at hn
  have ii : Integrable (fun z => f z ^ n) μ := (cf.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

  have jj : Integrable (fun z => g z ^ n) μ := (cg.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  classical
  refine hn.not_ge ?_
  calc
    _ = ∫ z, s.indicator (fun _ => t^n) z ∂μ := by
      rw [integral_indicator ho.measurableSet, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z, f z ^ n ∂μ := by
      apply integral_mono ((integrable_const _).indicator ho.measurableSet) ii
      intro z
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]
        exact pow_le_pow_left₀ pos.le (le_of_lt hz) _
      · rw [Set.indicator_of_notMem hz]
        exact pow_nonneg (hf z) _
    _ = ∫ z, g z ^ n ∂μ := h n
    _ ≤ ∫ _ : K, g y ^ n ∂μ := integral_mono jj (integrable_const _)
      (fun z => pow_le_pow_left₀ (hg z) (hy (Set.mem_univ z)) _)
    _ = _ := by simp

end OAI.NumberTheory.Langlands.WireSys
