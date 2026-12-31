module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
import OAI.MeasureTheory.Langlands.LogLayer

/-! # Log tails bound integrals -/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure (TimeGroup G)}

lemma LogTail.log_bound (h : LogTail μ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : TimeGroup G → ℝ) {M L : ℝ}, 0 < M → M ≤ L →
        AEMeasurable f μ → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ M) →
        (∀ z, T < |z.1.toAdd| → f z = 0) →
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ expBox r, f z ≤ L * r) →
        (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤
          ENNReal.ofReal (C * M * (Real.log (2 * L / M) + 1)) := by
  obtain ⟨C,hC,ht⟩ := h T
  refine ⟨C,hC,?_⟩
  intro f M L hM hL hm hn hb hs he
  have hLp := hM.trans_le hL
  apply log_layer hM hL hC hm hn hb
  intro t ht'
  have hr : t / L ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ht'.1 hLp, (div_le_one hLp).mpr (ht'.2.trans hL)⟩
  refine le_trans (measure_mono ?_) (ht _ hr.1 hr.2)
  intro z hz
  change t < f z at hz
  refine ⟨le_of_not_gt fun h => ((ht'.1).trans hz).ne' (hs _ h), fun he' => hz.not_ge ?_⟩
  simpa [mul_div_cancel₀ _ hLp.ne'] using he _ hr _ he'

lemma LogTail.integrable {E : Type*} [NormedAddCommGroup E] (h : LogTail μ)
    {f : TimeGroup G → E} {M T L : ℝ}
    (hm : AEStronglyMeasurable f μ) (hb : ∀ z, ‖f z‖ ≤ M)
    (hs : ∀ z, T < |z.1.toAdd| → f z = 0)
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ expBox r, ‖f z‖ ≤ L * r) :
    Integrable f μ := by
  obtain ⟨_,_,hc⟩ := h.log_bound T
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (hc (fun z => ‖f z‖) (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))
    (le_max_left _ L) hm.norm.aemeasurable (fun _ => norm_nonneg _)
    (fun z => (hb z).trans (le_max_right ..)) ?_ ?_) ENNReal.ofReal_lt_top
  · exact fun z hz => by rw [hs z hz, norm_zero]
  · exact fun _ hr _ hz => (he _ hr _ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hr.1.le)

end OAI.NumberTheory.Langlands.TimeGroup
