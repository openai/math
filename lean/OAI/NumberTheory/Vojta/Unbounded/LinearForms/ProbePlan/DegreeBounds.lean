module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Format
import Mathlib.Tactic.Positivity

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Nonempty α]

lemma quota_le (T : ℕ) (b : β) (e : τ) :
    F.quota T b e * Fintype.card α ≤ T * F.mass b e := by
  have h : (F.quota T b e : ℝ) ≤ (T : ℝ) * F.mass b e / Fintype.card α := by
    unfold quota
    set r := (T : ℝ) * _ with hr
    rcases le_total 0 r with hr0 | hr0
    · apply (Nat.floor_le hr0).trans
      rw [hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))) (by positivity)
    · rw [Nat.floor_of_nonpos hr0, Nat.cast_zero]
      positivity
  exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card α)).mp h

lemma degH_le (T J : ℕ) (b : β) : F.degH T J b ≤ k * T := by
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  calc
    F.degH T J b * Fintype.card α
      ≤ ∑ e, T * F.mass b e * F.len e := by
        rw [degH, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_right_comm]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans
          (F.quota_le T b e))
    _ = ∑ i : α, T * ∑ e, F.mult e (idx b i) * F.len e := by
      simp only [mass, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : α, T * k := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (F.budget _)
    _ = _ := by simp; ac_rfl

lemma degH_add_L (T J : ℕ) (b : β) :
    F.degH T J b + F.L T J b = (k + 1) * T :=
  Nat.add_sub_of_le ((F.degH_le T J b).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
