module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheets
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds

/-! # Height bounds for lifting points through algebraic comparison sheets -/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Arith Elim MvPolynomial

private lemma sheetLift_heightBound {r d m : ℝ} {k : ℕ}
    (hr : 4 ≤ r) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : 1 + m ≤ 4 ^ k) (n : ℕ) :
    4 * (4 + m * d + d + d * r) ^ n ≤ (r + d) ^ ((k + 2) * n + 1) := by
  have hs : 4 ≤ r + d := hr.trans (le_add_of_nonneg_right hd)
  have hr0 : 0 ≤ r := by linarith only [hr]
  have h1 : 4 + d + d * r ≤ (r + d) ^ 2 := by
    nlinarith only [hr, hd]
  have h2 : d ≤ (r + d) ^ 2 := by
    linarith only [h1, mul_nonneg hd hr0]
  rw [pow_succ', pow_mul]
  refine mul_le_mul hs (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity) (by positivity)
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hk.trans (pow_le_pow_left₀ (by norm_num) hs k)) (sq_nonneg (r + d)))
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hm]

/-- On each sheet, algebraic values of the selected coordinates give all
coordinates algebraic, with a polynomial cost bound. -/
lemma ComparisonApproximation.exists_heightBound {ι : Type} [Fintype ι] {x : ι → ℂ} (a : ComparisonApproximation x) :
    ∃ d : ℕ, ∀ n, ∀ b ∈ a.Z n, ∀ r, HasBoundedHeightCost (b ∘ a.idx) r → HasBoundedHeightCost b ((r + a.H n) ^ d) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + (Nat.card (Fin a.m) : ℝ))
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨(k + 2) * Nat.card ι + 1, ?_⟩
  intro n b hb r hr
  refine HasBoundedHeightCost.mono ?_ (sheetLift_heightBound hr.four (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk.le _)
  apply hr.roots (Nat.cast_nonneg _)
  intro i
  obtain ⟨p, hd, hh, h⟩ := a.root n i
  refine ⟨p, ⟨by exact_mod_cast hd, hh⟩, ?_, ?_⟩
  · intro hz
    apply (h b hb).2
    change aeval (snoc (b ∘ a.idx) (b i)) _ = 0
    rw [← eval_atTuple, atTuple_pderiv_none, hz, map_zero, Polynomial.eval_zero]
  · rw [Polynomial.IsRoot, eval_atTuple]
    exact (h b hb).1

end OAI.NumberTheory.Transcendence.IteratedPeriods
