module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Absorbing a triangular recurrence
-/

public section
namespace OAI.NumberTheory.Langlands.Price

lemma triangular {d : ℕ} {v : ℕ → ℝ} {K M : ℝ} (k : 0 ≤ K) (m : 0 ≤ M)
    (base : v d ≤ M) (step : ∀ i < d, v i ≤ M + K * v (i+1)) :
    ∀ i ≤ d, v i ≤ (K+1)^d * M := by
  have u : 1 ≤ K+1 := by linarith
  intro i hi
  suffices v i ≤ (K+1)^(d-i) * M from this.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u (Nat.sub_le ..)) m)
  induction hi using Nat.decreasingInduction with
  | self => simpa
  | of_succ i h ih =>
    rw [show d-i = d-(i+1)+1 by omega,pow_succ]
    linarith only [step i h,mul_le_mul_of_nonneg_left ih k,
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := d-(i+1)) u) m]

end OAI.NumberTheory.Langlands.Price
