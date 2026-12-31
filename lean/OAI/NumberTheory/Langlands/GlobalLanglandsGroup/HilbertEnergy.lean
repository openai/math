module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.EnergyLemmas

/-!
# Measuring the energy of Hilbert-space vectors

Supporting lemmas for transfer by approximating evaluations using
smoothing operators.
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma parseval (e : HilbertBasis ι ℂ H) (x : H) :
    ‖x‖ₑ ^ 2 = ∑' i, ‖⟪x, e i⟫_ℂ‖ₑ ^ 2 := by
  have h : HasSum (fun i => ‖⟪x, e i⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
    convert! Complex.hasSum_re (e.hasSum_inner_mul_inner x x) using 1
    ext i
    rw [← inner_conj_symm (e i) x, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]

private lemma bessel [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e) (x : H) :
    ∑ i, ‖⟪x, e i⟫_ℂ‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inner_symm x]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (he.sum_inner_products_le x)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

lemma energy_le_of_basis [Countable ι] (e : HilbertBasis ι ℂ H)
    {v : X → H} (hv : Continuous v)
    {b : ℝ≥0∞} (h : ∀ s : Finset ι, ∑ i : s, ∫⁻ t, ‖⟪v t, e i⟫_ℂ‖ₑ ^ 2 ∂μ ≤ b) :
    (∫⁻ t, ‖v t‖ₑ ^ 2 ∂μ) ≤ b := by
  simp_rw [fun t => parseval e (v t)]
  rw [lintegral_tsum, ENNReal.tsum_eq_iSup_sum]
  · exact iSup_le fun s => by rw [← Finset.sum_attach]; exact h s
  · intro i
    exact ((hv.inner continuous_const).enorm.measurable.pow_const 2).aemeasurable

lemma sum_energy_le [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e)
    {v : ℕ → X → H} (hv : ∀ n, Continuous (v n)) {a : ι → X → ℂ}
    (ha : ∀ i, Measurable (a i))
    (hl : ∀ i t, Tendsto (fun n => ⟪v n t, e i⟫_ℂ) atTop (𝓝 (a i t))) :
    (∑ i, ∫⁻ t, ‖a i t‖ₑ ^ 2 ∂μ) ≤ ⨆ n, ∫⁻ t, ‖v n t‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_finsetSum _ (fun i _ => (ha i).enorm.pow_const 2)]
  refine lintegral_le_of_tendsto (g := fun n t => ∑ i, ‖⟪v n t, e i⟫_ℂ‖ₑ ^ 2) ?_ ?_ ?_
  · intro t
    exact tendsto_finsetSum _ (fun i _ =>
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (hl i t).enorm)
  · intro n
    exact Finset.measurable_fun_sum _ (fun _ _ =>
      ((hv n).inner continuous_const).enorm.measurable.pow_const 2)
  · intro n
    exact le_iSup_of_le n (lintegral_mono (fun _ => bessel he _))

/-- Lower semicontinuity under testing against contractions. -/
lemma enorm_sq_le_liminf {x : H} {v : ℕ → H} {y : H} (hy : ‖y‖ ≤ ‖x‖)
    (h : Tendsto (fun n => ⟪v n, y⟫_ℂ) atTop (𝓝 ⟪x, x⟫_ℂ)) :
    ‖x‖ₑ ^ 2 ≤ liminf (fun n => ‖v n‖ₑ ^ 2) atTop := by
  have lower (n : ℕ) :
      ENNReal.ofReal (2 * (⟪v n, y⟫_ℂ).re - ‖x‖ ^ 2) ≤ ‖v n‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hle := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
      (v n) y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (‖x‖ - ‖v n‖)])
  have ht : Tendsto (fun n ↦ ENNReal.ofReal (2 * (⟪v n, y⟫_ℂ).re - ‖x‖ ^ 2))
      atTop (𝓝 (‖x‖ₑ ^ 2)) := by
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Complex.continuous_re.continuousAt.tendsto.comp h).const_mul 2).sub_const (‖x‖ ^ 2))
    simpa only [Function.comp_def, hx, two_mul, add_sub_cancel_right,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ht
  exact ht.liminf_eq.ge.trans (liminf_le_liminf (.of_forall lower))

lemma tendsto_energy {v : ℕ → X → H} (hv : ∀ n, Continuous (v n))
    (h : ∀ m t x, ∃ y : H, ‖y‖ ≤ ‖x‖ ∧
      Tendsto (fun n => ⟪v n t, y⟫_ℂ) atTop (𝓝 ⟪v m t, x⟫_ℂ)) :
    Tendsto (fun n => ∫⁻ t, ‖v n t‖ₑ ^ 2 ∂μ) atTop (𝓝 (⨆ n, ∫⁻ t, ‖v n t‖ₑ ^ 2 ∂μ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine iSup_le fun m => le_trans ?_ (lintegral_liminf_le
      (fun n => (hv n).enorm.measurable.pow_const _))
    refine lintegral_mono (fun t => ?_)
    obtain ⟨y, hy, hl⟩ := h m t (v m t)
    exact enorm_sq_le_liminf hy hl
  · exact limsup_le_of_le (h := .of_forall (le_iSup _))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
