module

public import OAI.NumberTheory.Langlands.Law.Blocks
public import OAI.NumberTheory.Langlands.Law.Dyadic
import Mathlib.Algebra.Order.Chebyshev

/-! # A dyadic Bessel estimate -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Law.Blocks

open Real Finset

variable {ι : Type*} [Fintype ι] {n : ℕ} (b : Blocks ι n)

/-- If changes of a profile across dyadic steps have l² norm bounded linearly
in the level, then its value at the start position cannot be much larger
than the mean. -/
theorem start_le (c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, j < n → ∑ i, (c i - c (b.step j i))^2 ≤ (B * (j+1))^2) :
    c b.start ≤ (∑ i, c i) / Fintype.card ι + 8*B := by
  let d (j) := - (∑ i ∈ b.part j, c i) / 2^j
  suffices d n ≤ d 0 + 16 * (B/2) by
    simp only [d, b.begin_eq, b.end_eq, sum_singleton, neg_div,
      pow_zero, div_one] at this
    rw [b.card, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [this]
  apply dyadic_normalized_le n d (by positivity)
  intro j hj
  let m : ℝ := 2 ^ j
  have hm : 0 < m := by unfold m; positivity
  let z i := c i - c (b.step j i)

  have hz : ∑ i ∈ b.part j, z i ≤ √m * (B * (j+1)) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans sq_sum_le_card_mul_sum_sq
    rw [b.card_part _ hj.le, Nat.cast_pow, Nat.cast_ofNat, mul_pow, Real.sq_sqrt hm.le]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
      (h j hj)
  have he : d (j+1) - d j = (∑ i ∈ b.part j, z i) / (m * 2) := by
    dsimp only [d, z, m]
    rw [b.double _ hj, sum_disjUnion, sum_map, pow_succ, sum_sub_distrib]
    simp only [Equiv.coe_toEmbedding]
    ring
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg m))
  rw [← mul_assoc, Real.mul_self_sqrt hm.le]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.Law.Blocks

