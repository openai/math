module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Elementary polarization bound via square-sum of steps
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold

variable {α : Type*} (l h : α → α) (m D : α → ℝ) (K : ℝ)
  (bm : ∀ a, m a ∈ Set.Icc 0 K)
  (hm : ∀ a, m (l a) + m (h a) = m a + m a)
  (hD : ∀ a, 2 * D a ≤ D (l a) + D (h a))
  (bD : ∀ a, D a ≤ 2 * (m a - m (l a)))
include bm hm hD bD

private lemma variance (ε : ℝ) (hε : 0 < ε) (n : ℕ) (a : α) :
    n * ε * (D a - ε) ≤ K^2 - m a^2 := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    rcases bm a with ⟨_, _⟩
    nlinarith
  | succ n ih =>
    have iu := ih (h a)
    rw [show m (h a) = m a + m a - m (l a) by linarith [hm a]] at iu
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (hD a) (mul_nonneg (Nat.cast_nonneg n) hε.le),
      mul_le_mul_of_nonneg_left (bD a) hε.le,
      ih (l a), sq_nonneg (m a - m (l a) - ε)]

/-- Polarize a state repeatedly with fair coins. The mean is a bounded
martingale, and the defect a submartingale bounded above by twice
the (predictable) martingale step-size. So defect can't start positive:
step-sizes tend to zero by summable variances. -/
lemma bellman (a : α) : D a ≤ 0 := by
  by_contra! hp
  obtain ⟨ε, hε, hd⟩ := exists_between hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((K^2 - m a^2) / (ε * (D a - ε)))
  rw [div_lt_iff₀ (mul_pos hε (sub_pos.mpr hd)), ← mul_assoc] at hn
  exact hn.not_ge (variance l h m D K bm hm hD bD ε hε n a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
