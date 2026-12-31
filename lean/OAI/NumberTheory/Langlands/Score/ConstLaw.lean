module

public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! # The law of a constant score -/

public section
namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem law_constant (x : ℝ) :
    (constant x : Score L).law = (rk (⊤ : L)).toNNReal • Measure.dirac x := by
  refine law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (rk_nonneg _)]
  by_cases h : t ≤ x <;> simp [measureReal_def, h]

theorem law_zero :
    (0 : Score L).law = (rk (⊤ : L)).toNNReal • Measure.dirac 0 :=
  law_constant 0

end OAI.NumberTheory.Langlands.Score
