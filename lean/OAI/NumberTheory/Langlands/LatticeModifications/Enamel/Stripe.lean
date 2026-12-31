module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Splitting batches

Rebatching (Papers 4/5). The implementation uses a gate convention:
there are n+1 kit batches 0 to n; the last several are spares. We
display the usable part as a storyboard of successive batches in
the manuscript sense ("stripes"). Kit batch b has 2^b **bins**.
The stripes use these bins in order (except unite the first two into
one stripe). Take 2^n − 2 stripes 0-based, from kit batches through
n − 1; subsequent space reserved, e.g. for permanent markers.
Because stripe numbers are exponential in kit batch numbers, the
ratio used by any inventory leaving more and more spare kit batches
goes to zero.

Here: just the numerical part.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

def stripes (n : ℕ) : ℕ := 2 ^ n - 2

/-- Stripe number of bin i in kit batch b. Zero-based. -/
def stripe (b i : ℕ) : ℕ := 2 ^ b + i - 2

theorem stripe_mono {b b' i i' : ℕ} (hi : i < 2 ^ b)
    (h : b < b' ∨ b = b' ∧ i ≤ i') :
    stripe b i ≤ stripe b' i' := by
  unfold stripe
  rcases h with h | ⟨rfl, h⟩
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) h
    change 2 ^ (b + 1) ≤ _ at w
    rw [Nat.pow_succ] at w
    omega
  · omega

/-- Each stripe contains (at least) a whole bin of some b > 0. -/
theorem stripe_filled {n j : ℕ} (h : j < stripes n) :
    ∃ b, 0 < b ∧ b < n ∧ ∃ i, i < 2 ^ b ∧ stripe b i = j := by
  induction n with
  | zero => simp [stripes] at h
  | succ n ih =>
    by_cases h' : j < stripes n
    · obtain ⟨b, b0, bn, k⟩ := ih h'
      exact ⟨b, b0, Nat.lt_succ_of_lt bn, k⟩
    by_cases hn : n = 0
    · simp [hn, stripes] at h
    refine ⟨n, Nat.pos_of_ne_zero hn, Nat.lt_succ_self _,
      j + 2 - 2 ^ n, ?_, ?_⟩
    · rw [stripes, Nat.pow_succ] at h
      omega
    · unfold stripe
      unfold stripes at h'
      omega

theorem stripes_ge {n : ℕ} (hn : 2 ≤ n) : n ≤ stripes n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    unfold stripes at *
    rw [Nat.pow_succ]
    omega

/-- Arbitrarily small fraction given growing gates. -/
theorem stripe_bill {n k b i : ℕ} (hi : i < 2 ^ b) (h : b + (k + 2) ≤ n) :
    k * (stripe b i + 1) ≤ stripes n := by
  have sm : stripe b i + 1 ≤ 2 ^ (b + 1) := by
    rw [stripe, Nat.pow_succ]
    omega
  have less : 2 ^ (k + (b + 1)) * 2 ≤ 2 ^ n := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ k * 2 ^ (b + 1) := Nat.mul_le_mul (Nat.lt_two_pow_self.le) sm
    _ ≤ stripes n := by
      rw [← Nat.pow_add]
      have := stripes_ge (by omega : 2 ≤ n)
      unfold stripes at *
      omega

-- Larger than all our polynomial-times-exponential counts.
theorem storyboard_scale {n : ℕ} (hn : 8 ≤ n) :
    n ^ 2 * 2 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have a : (n + 1)^2 ≤ 4 * n ^ 2 := calc
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
    rw [Nat.factorial_succ, Nat.pow_succ 2]
    calc
      _ ≤ (4*n^2) * (2^n * 2) := Nat.mul_le_mul_right _ a
      _ = 8 * (n^2 * 2^n) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
