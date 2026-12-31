module

public import OAI.NumberTheory.Langlands.ScoreLaw
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Law of an individual flag
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score L)

private theorem exists_law : ∃ μ : Measure ℝ, F.IsLaw μ ∧
    (∀ t, μ.real (Ioi t) = rk (F.gt t)) ∧ μ.real univ = rk (⊤ : L) := by
  let := Ranked.metricSpace L
  let f : StieltjesFunction ℝ := {
    toFun t := -rk (F.gt t)
    mono' := fun _ _ h => neg_le_neg (rk_mono (F.gt_antitone h))
    right_continuous' t := continuousWithinAt_Ioi_iff_Ici.mp
      (((continuous_rk.tendsto _).comp (F.tendsto_gt_right t)).neg) }
  have hl : Tendsto f atBot (𝓝 (-rk (⊤ : L))) :=
    ((continuous_rk.tendsto _).comp F.tendsto_gt_atBot).neg
  have hu : Tendsto f atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -rk (⊥ : L) by simp]
    exact ((continuous_rk.tendsto _).comp F.tendsto_gt_atTop).neg
  have hm (t : ℝ) : Function.leftLim f t = -rk (F.ge t) :=
    leftLim_eq_of_tendsto (((continuous_rk.tendsto _).comp (F.tendsto_gt_left t)).neg)
  refine ⟨f.measure, ⟨f.isFiniteMeasure hl hu, fun t => ?_⟩, fun t => ?_, ?_⟩
  · rw [measureReal_def, f.measure_Ici hu, hm, zero_sub, neg_neg,
      ENNReal.toReal_ofReal (rk_nonneg _)]
  · rw [measureReal_def, f.measure_Ioi hu, show f t = -rk (F.gt t) from rfl, zero_sub,
      neg_neg, ENNReal.toReal_ofReal (rk_nonneg _)]
  · rw [measureReal_def, f.measure_univ hl hu, zero_sub, neg_neg,
      ENNReal.toReal_ofReal (rk_nonneg _)]

public theorem isLaw : F.IsLaw F.law := by
  obtain ⟨μ,h,-⟩ := exists_law F
  exact F.isLaw_of_exists ⟨μ,h⟩

public theorem law_unique {μ : Measure ℝ} (h : F.IsLaw μ) : F.law = μ := by
  have : IsFiniteMeasure μ := h.1
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [← ofReal_measureReal (μ := F.law), ← ofReal_measureReal (μ := μ), h.2, F.isLaw.2]

@[simp] public theorem law_real_Ici (t : ℝ) : F.law.real (Ici t) = rk (F.ge t) := F.isLaw.2 t

@[simp] public theorem law_real_Ioi (t : ℝ) : F.law.real (Ioi t) = rk (F.gt t) := by
  obtain ⟨μ,h,h',-⟩ := exists_law F
  rw [F.law_unique h, h']

@[simp] public theorem law_real_univ : F.law.real univ = rk (⊤ : L) := by
  obtain ⟨μ,h,-,h'⟩ := exists_law F
  rw [F.law_unique h, h']

end OAI.NumberTheory.Langlands.Score
