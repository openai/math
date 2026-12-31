module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open scoped ENNReal

/-- Bounded by a constant times log(2/r) on (0,1]. -/
@[expose] def LogCost (f : ℝ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → f r ≤ ENNReal.ofReal (C * Real.log (2 / r))

namespace LogCost

variable {f g : ℝ → ℝ≥0∞}

lemma mono (hg : LogCost g) (h : ∀ r, 0 < r → r ≤ 1 → f r ≤ g r) : LogCost f := by
  obtain ⟨C,hC,hg⟩ := hg
  exact ⟨C,hC, fun r hr hr' ↦ (h r hr hr').trans (hg r hr hr')⟩

private lemma log_le {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Real.log 2 ≤ Real.log (2/r) :=
  Real.log_le_log (by norm_num) ((le_div_iff₀ hr).mpr (by linarith))

lemma add (hf : LogCost f) (hg : LogCost g) : LogCost (fun r ↦ f r + g r) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D, by positivity, fun r hr hr' ↦ ?_⟩
  have : 0 ≤ Real.log (2 / r) := le_trans (by positivity) (log_le hr hr')
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hf r hr hr') (hg r hr hr')

lemma mul (hf : LogCost f) {c : ℝ≥0∞} (hc : c < ∞) :
    LogCost (fun r ↦ c * f r) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨c.toReal*C, by positivity, fun r hr hr' ↦ ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hc.ne]
  exact mul_le_mul_right (hf r hr hr') _

lemma const {c : ℝ≥0∞} (hc : c < ∞) : LogCost (fun _ ↦ c) := by
  refine ⟨c.toReal / Real.log 2, by positivity, fun r hr hr' ↦ ?_⟩
  nth_rw 1 [← ENNReal.ofReal_toReal hc.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (log_le hr hr') (by positivity)

lemma shrink (hf : LogCost f) {c : ℝ} (hc : 1 ≤ c) : LogCost (fun r ↦ f (r/c)) := by
  obtain ⟨C,hC,hf⟩ := hf
  have h : 0 ≤ Real.log c := Real.log_nonneg hc
  refine ⟨C * (1 + Real.log c / Real.log 2), by positivity, fun r hr hr' ↦ ?_⟩
  apply (hf _ (by positivity) (div_le_one_of_le₀ (hr'.trans hc) (by positivity))).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show 2/(r/c) = 2/r*c by field_simp, Real.log_mul (by positivity) (by positivity),
    mul_assoc C]
  gcongr
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  gcongr
  exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (log_le hr hr') h)

end LogCost
end OAI.NumberTheory.Langlands.TimeGroup
