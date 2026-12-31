module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# First exits

Dyadic argument in P2 Lemma `fc:picard:firstexit`.
Applied to the value `z` of *one character* at the difference of the two
readings in the compact idèle-class quotient. Thus we need no metric on
that group: the circle chordal distance suffices.

Compare the weighted error at a dyadic power with the next error; the
coefficient contracts by 4/7 if the error is < 1/4 and otherwise we charge
the full trivial bound to the bad set at the earlier power. Already depth
`j` on the log-norm shell [`j`,`j+1`) suffices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open Finset Real

private theorem dist_one_le {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ≤ 2 := by
  simpa [hz, one_add_one_eq_two] using norm_sub_le z (1 : ℂ)

private theorem chord_step {z : ℂ} (h : ‖z - 1‖ < 1 / 4) :
    ‖z - 1‖ ≤ (4 / 7) * ‖z ^ 2 - 1‖ := by
  rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring, norm_mul, ← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have ht := norm_sub_le (z + 1) (z - 1)
  rw [show z + 1 - (z - 1) = 2 by ring, Complex.norm_ofNat] at ht
  linarith

/-- Iterate comparison through `n` doublings. -/
private theorem iterateStep (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ k, f k ≤ 4 / 7 * f (k + 1) + 2 ^ k * B) (n : ℕ) :
    f 0 ≤ (4 / 7) ^ n * (f n + n * (2 ^ n * B)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    rw [pow_succ, mul_assoc, pow_succ, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hstep n, show 0 ≤ (↑n + 1) * (2 ^ n * B) by positivity]

private theorem window {ι : Type*} (w : ι → ℝ) (z : ι → ℂ) (j : ℕ) (s : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ = 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hall : ∑ i ∈ s, w i ≤ R)
    (hbad : ∀ k : ℕ,
      ∑ i ∈ s with 1 / 4 ≤ ‖z i ^ (2 ^ k : ℕ) - 1‖, w i ≤ 2 ^ k * (R * exp (-j))) :
    ∑ i ∈ s, w i * ‖z i - 1‖ ≤ (4 / 7) ^ j * ((j + 1) * (2 * R)) := by
  let f (k : ℕ) := ∑ i ∈ s, w i * ‖z i ^ (2 ^ k : ℕ) - 1‖
  have fz (i) (k : ℕ) : ‖z i ^ (2 ^ k : ℕ) - 1‖ ≤ 2 :=
    dist_one_le (by rw [norm_pow, hz, one_pow])
  have hj : f j ≤ 2 * R := calc
    _ ≤ ∑ i ∈ s, w i * 2 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (fz i j) (hw i)
    _ ≤ _ := by rw [← sum_mul]; linarith
  have step (k) : f k ≤ 4 / 7 * f (k + 1) + 2 ^ k * (2 * (R * exp (-j))) := calc
    _ ≤ 4 / 7 * f (k + 1) +
        2 * ∑ i ∈ s with 1 / 4 ≤ ‖z i ^ (2 ^ k : ℕ) - 1‖, w i := by
      unfold f
      rw [mul_sum, sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split_ifs with h
      · apply le_add_of_nonneg_of_le
        · have := hw i
          positivity
        · rw [mul_comm 2]
          exact mul_le_mul_of_nonneg_left (fz i k) (hw i)
      · rw [mul_zero, add_zero, mul_left_comm, pow_succ, pow_mul]
        exact mul_le_mul_of_nonneg_left (chord_step (lt_of_not_ge h)) (hw i)
    _ ≤ _ := by linarith [hbad k]
  have hje : 2 ^ j * exp (-j) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul, ← mul_one (j : ℝ),
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le j
  rw [show ∑ i ∈ s, w i * ‖z i - 1‖ = f 0 by simp [f]]
  refine (iterateStep f _ (by positivity) step j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hje (by positivity : 0 ≤ (j : ℝ) * R)]

private theorem summable_bound (C : ℝ) :
    Summable (fun j : ℕ =>
      exp ((j + 1) / 2) * ((4 / 7) ^ j * ((j + 1) * (2 * (C * (j + 1)))))) := by
  have h : ‖exp (1 / 2) * (4 / 7)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    have e : exp (1 / 2) ^ 2 < 3 := by
      rw [sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]
      exact Real.exp_one_lt_three
    nlinarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have ht := (summable_nat_add_iff 1).mpr hs
  apply (ht.mul_left (7 / 4 * (2 * C))).congr
  intro j
  rw [mul_pow, ← Real.exp_nat_mul, pow_succ, Nat.cast_add, Nat.cast_one,
    show ((j : ℝ) + 1) * (1 / 2) = (j + 1) / 2 by ring]
  ring

/-- First-exit summability. For a log-size `x` (typically log norm),
assume on each unit window a crude bound on the weight, and a much
stronger bound when restricting to points where the phase error at the
indicated dyadic power exceeds 1 / 4. Then the first-power error is summable
even after multiplying by square root of size. To exclude finitely many
windows, use zero weight there. -/
theorem summable_firstExit {ι : Type*} (w : ι → ℝ) (z : ι → ℂ) (x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hall : ∀ (j : ℕ) (s : Finset ι), (∀ i ∈ s, ⌊x i⌋₊ = j) →
      ∑ i ∈ s, w i ≤ C * (j + 1))
    (hbad : ∀ (j k : ℕ) (s : Finset ι), (∀ i ∈ s, ⌊x i⌋₊ = j) →
      (∀ i ∈ s, 1 / 4 ≤ ‖z i ^ (2 ^ k : ℕ) - 1‖) →
      ∑ i ∈ s, w i ≤ 2 ^ k * (C * (j + 1) * exp (-j))) :
    Summable (fun i => exp (x i / 2) * w i * ‖z i - 1‖) := by
  apply summable_of_sum_le
  · intro i
    have := hw i
    change 0 ≤ exp (x i / 2) * w i * _
    positivity
  intro s
  let jshell (i : ι) := ⌊x i⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ s, jshell i ∈ s.image jshell from fun i hi => mem_image_of_mem _ hi)]
  refine le_trans ?_ ((summable_bound C).sum_le_tsum (s.image jshell)
    (fun j _ => by positivity))
  apply sum_le_sum
  intro j _
  let t := s.filter fun i => jshell i = j
  have ht (i) (hi : i ∈ t) : ⌊x i⌋₊ = j := (mem_filter.mp hi).2
  refine le_trans (b := exp ((j + 1) / 2) * ∑ i ∈ t, w i * ‖z i - 1‖) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    gcongr
    · exact hw i
    · rw [← ht i hi]
      exact (Nat.lt_floor_add_one _).le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine window w z j t hw hz (by positivity) (hall j t ht) (fun k => hbad j k _
      (fun i hi => ht i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2))

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
