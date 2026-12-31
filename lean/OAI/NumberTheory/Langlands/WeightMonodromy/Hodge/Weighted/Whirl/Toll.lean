module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Whirl
public import OAI.NumberTheory.Langlands.PrimeDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cost of trimming a band
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real

namespace Whirl

/-- Band ratio. L = high span. -/
def ratio (L : ℝ) := exp (L + 1/16)

private theorem decreasing {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ log x) (h : x ≤ y) :
    log y / y ≤ log x / x := by
  have hy := hx.trans_le h
  rw [div_le_div_iff₀ hy hx]
  have g := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at g
  nlinarith only [g, hl, h]

variable {p : ℕ} [Fact p.Prime] {L δ : ℝ} {m z : ℕ}

theorem Permit.far (h : Permit p L m z) : 1 ≤ y p z := by
  rw [← exp_le_exp, exp_y]
  exact (exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 100)).trans
    (((h.wide.trans h.toT).trans h.T_H).trans (h.H_U.trans (le_self_pow₀ U_one (by decide))))

/-- We may ban the trimmed primes, paying at most δ by log-per-prime weight. -/
theorem Permit.ban (h : Permit p L m z) {P : Nat.Primes → Prop}
    (ht : Trim (start p z) (ratio L) δ P) :
    ∃ s : Finset Nat.Primes, (∑ q ∈ s, logPrime q / q.val) ≤ δ ∧
      ∀ q ∉ s, y p z ≤ logPrime q → logPrime q ≤ y p z + L + 1/16 → P q := by
  obtain ⟨s, hs, hold⟩ := ht
  let Y := start p z
  have hy : 0 < Y := start_pos ..
  refine ⟨s.filter fun q => Y ≤ (q.val : ℝ), ?_, ?_⟩
  · calc
      _ ≤ ∑ _q ∈ s.filter (fun q => Y ≤ (q.val : ℝ)), log Y / Y :=
        Finset.sum_le_sum (fun _ hq => decreasing hy h.far (Finset.mem_filter.mp hq).2)
      _ ≤ δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hy]
        exact le_trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le ..)) (zero_le_one.trans h.far)) hs
  · intro q hq h₁ h₂
    have pos : (0 : ℝ) < q.val := Nat.cast_pos.mpr q.prop.pos
    have low := (log_le_log_iff hy pos).mp h₁
    refine hold q ⟨low, (log_le_log_iff pos (mul_pos (exp_pos _) hy)).mp ?_⟩
      (fun hs => hq (Finset.mem_filter.mpr ⟨hs,low⟩))
    rw [log_mul (exp_pos _).ne' hy.ne', log_exp, add_comm, ← add_assoc]
    exact h₂

end Whirl

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
