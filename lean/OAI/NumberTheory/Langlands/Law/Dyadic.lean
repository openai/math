module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Dyadic estimates

Elementary real estimates used when accumulating costs of operations at
dyadic levels. We can afford unary coding of the level.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law

open Real

/-- Iteration from one block to the full set of blocks, doubling at a
time. Proof uses an invariant with a linear reserve term. -/
theorem dyadic_le (n : ℕ) (d : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, j < n → d (j+1) ≤ √2 * (d j + B * (j+1))) :
    d n ≤ √(2 ^ n) * (d 0 + 16 * B) := by
  have bound (m : ℕ) (hm : m ≤ n) :
      d m + B * (4 * m + 16) ≤ √(2 ^ m) * (d 0 + 16 * B) := by
    induction m with
    | zero => simp [mul_comm]
    | succ m ih =>
      calc
        _ ≤ √2 * (d m + B * (4 * m + 16)) := by
            have hsqrt : 7/5 ≤ √2 := by exact Real.le_sqrt_of_sq_le (by norm_num)
            have hp : 0 ≤ B * (3 * (m : ℝ) + 15) := by positivity
            push_cast
            linarith only [h m hm, mul_le_mul_of_nonneg_right hsqrt hp, hB,
              show 0 ≤ B * (m:ℝ) by positivity]
        _ ≤ √2 * (√(2 ^ m) * (d 0 + 16 * B)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by positivity)
        _ = _ := by rw [pow_succ', sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  exact (le_add_of_nonneg_right (by positivity)).trans (bound n le_rfl)

theorem dyadic_normalized_le (n : ℕ) (d : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, j < n → √(2 ^ j) * (d (j+1) - d j) ≤ B * (j+1)) :
    d n ≤ d 0 + 16 * B := by
  have h' := dyadic_le n (fun j => √(2 ^ j) * d j) hB (by
    intro j hj
    rw [pow_succ', sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h j hj]) (by positivity))
  simpa using le_of_mul_le_mul_left h' (by positivity)

end OAI.NumberTheory.Langlands.Law

