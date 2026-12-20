module
public import OAI.NumberTheory.ShaAV.Seed.Sec

import OAI.NumberTheory.ShaAV.Seed.Volume.Avoid
import OAI.NumberTheory.ShaAV.Seed.Volume.DetEstimate
import OAI.NumberTheory.ShaAV.Seed.SecPower

/-!
# Probe sections with a simultaneous local lower bound

We will need a flexible multiplier in the determinant. We choose it
at each place separately, to attain a large evaluation at all intersection
points simultaneously. It suffices to use linear combinations of powers
of coordinate sections pulled back under multiplication. Thus the local
metric-comparison loss is proportional, in log terms, to `l`, not the full
degree `n^2 * l`. Combining several coordinates and avoiding cancellation
costs an extra archimedean loss logarithmic in the number of points.
-/

namespace SAV.Volume

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC Real

public lemma probe (X : AV) [MetricKit] [X.Standard] [X.Algebraic]
    {Z : Type*} [Fintype Z] (root : Z → X) (n l : ℕ) (w : World) {L R : ℝ}
    (hL : log (Fintype.card X.ι) ≤ L) (hZ : log (2 * (Fintype.card Z + 1)) ≤ L)
    (hR : winf L w + l * log (X.slack w) ≤ R) :
    ∃ p ∈ X.sec n l, (∀ x, X.Rat alg x → p x ∈ alg) ∧
      (∀ x, X.fee n l w p x ≤ exp R) ∧
      ∀ z, exp (-R) ≤ X.fee n l w p (root z) := by
  haveI : Nonempty X.ι := ⟨X.lead 0⟩
  let q (i : X.ι) (x : X) := X.coord (n • x) i ^ l
  choose peak hp using fun z => X.exists_peak w (n • root z)
  obtain ⟨a, ha, hl⟩ := avoid w (fun z i => q i (root z)) peak
  let p := ∑ i, a i • q i
  have ep x : p x = ∑ i, a i * q i x := Finset.sum_apply _ _ _
  have es : exp (l * log (X.slack w)) = (X.slack w) ^ l := by
    rw [exp_nat_mul, exp_log (X.slack.pos _)]
  refine ⟨p, (X.sec n l).sum_mem fun i _ =>
    (X.sec n l).smul_mem _ (X.sec_coord n l i), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨F, _, d⟩ := AV.Algebraic.exists_defined (X := X)
    have : X.Rat alg (n • x) := (d.mono (le_alg F)).rat_nsmul n hx
    rw [ep]
    exact sum_mem fun i _ => mul_mem (ha i).1 (pow_mem (this i) _)
  · intro x
    have t := X.meter_pos n l w x
    have hi (i) : w.v (a i * q i x) ≤
        exp (l * log (X.slack w) - log (X.meter n l w x)) := by
      rw [map_mul]
      refine (mul_le_of_le_one_left (w.v.nonneg _) (ha i).2).trans ?_
      rw [exp_sub, exp_log t, es, le_div_iff₀' t]
      unfold AV.meter q
      rw [map_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (X.weight_pos _ _).le (w.v.nonneg _))
        (X.weight_coord_le w _ _) _
    have := sum_estimate w hi
    rw [← ep, ← add_sub_assoc, exp_sub, exp_log t, le_div_iff₀ t] at this
    exact this.trans (exp_le_exp.mpr
      ((add_le_add_left (winf_mono hL w) _).trans hR))
  · intro z
    let B := log (2 * (Fintype.card Z + 1))
    have h := mul_le_mul_of_nonneg_left (hl z) (X.meter_pos n l w (root z)).le
    have low : exp (-(l * log (X.slack w))) ≤
        exp (winf B w) * X.fee n l w p (root z) := by
      rw [AV.fee, ep, ← mul_assoc, mul_comm _ (X.meter ..)]
      apply le_trans _ h
      rw [exp_neg, es, ← inv_pow]
      unfold AV.meter q
      rw [map_pow, (hp z).eq, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (X.slack.nonneg _)) (X.weight_lower w _) _
    rw [← div_le_iff₀' (exp_pos _), ← exp_sub] at low
    exact le_trans (exp_le_exp.mpr (by
      rw [sub_eq_add_neg, ← neg_add_rev]
      exact neg_le_neg ((add_le_add_left (winf_mono hZ w) _).trans hR))) low

end SAV.Volume
