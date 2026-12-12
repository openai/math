module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseTests

/-! # Root-mean-square bounds for tones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {X Q : Type} [Alphabet X] [Alphabet Q]

lemma moment_nonneg (z : X → ℂ) : 0 ≤ moment z :=
  Law.avg_nonneg _ fun _ _ => sq_nonneg _

lemma moment_le {d : ℝ} {z : X → ℂ} (hz : ∀ x, ‖z x‖ ≤ d) : moment z ≤ d^2 :=
  Law.avg_le _ fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hz x) _

lemma gauge_tone (z : X → ℂ) (w : Q → ℂ) :
    gauge (tone z w) ≤ √(2 * (moment z * moment w)) := by
  apply Real.sqrt_le_sqrt
  gcongr
  rw [moment, ← Law.avg_mul_const]
  apply Law.avg_mono
  intro x _
  rw [moment, ← Law.avg_const_mul]
  apply Law.avg_mono
  intro q _
  rw [tone, ← mul_pow, ← norm_mul]
  exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (Complex.re_le_norm _)

lemma gauge_uniform {z : X → ℂ} {w : Q → ℂ} {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : ∀ x, ‖z x‖ ≤ d) (hw : ∀ q, ‖w q‖ ≤ e) :
    gauge (tone z w) ≤ 2 * (d * e) := by
  apply (gauge_tone ..).trans
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow]
  exact mul_le_mul (by norm_num)
    (mul_le_mul (moment_le hz) (moment_le hw) (moment_nonneg _) (sq_nonneg _))
    (mul_nonneg (moment_nonneg _) (moment_nonneg _)) (by norm_num)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
