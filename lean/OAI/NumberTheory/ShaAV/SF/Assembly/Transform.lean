module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Threshold

/- Modified from ShaFiniteness.Assembly.Transform; see also credits in ShaFiniteness. -/

/-!
# Transform tape witnesses to scale one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open Terminal OAI.NumberTheory.HeckeWeil.AR
universe u

variable [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ}

theorem AheadV.won {v s z : ℝ} {c : Step n k → Bool → ℝ}
    (h : AheadV v s z c) (hs : 0 < s)
    (p : Projection m moves M d)
    {S H : F L} (tr : len S = 0)
    {x : F M} {y : Step n k → F M} {b : ℝ}
    (hx : SimpleOn p.dom x) (hy : ∀ i, SimpleOn p.dom (y i))
    (close : dist (shift x b) (dil s (p.showFlag H)) ≤ √d * s)
    (sig : z * d ≤ pair x (p.showFlag S))
    (cost : ∀ i t, (p.link i t).cost x (y i) ≤ c i t * d) :
    p.Won S H v := by
  have pos := inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift x b), fun i => dil s⁻¹ (shift (y i) b),
    (hx.shift _).dil _, fun i => ((hy i).shift _).dil _, ?_, ?_⟩
  · rw [← inv_dil_dil hs (p.showFlag H), dist_dil pos.le, inv_mul_le_iff₀ hs, mul_comm]
    exact close
  have ht : len (p.showFlag S) = 0 := by
    rw [Projection.showFlag, p.grade.len_push, tr, mul_zero]
  simp only [Projection.merit, pair_dil_left pos.le, pair_shift_left, ht, mul_zero,
    add_zero, Link.cost_dil _ pos, Link.cost_shift, ← Finset.mul_sum]
  have sum_le : ∑ i, ∑ t, (p.link i t).cost x (y i) ≤ (∑ i, ∑ t, c i t) * d := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => cost i t
  rw [mul_left_comm _ s⁻¹, mul_left_comm width, ← mul_sub, le_inv_mul_iff₀ hs]
  unfold AheadV at h
  linarith only [mul_le_mul_of_nonneg_right h p.grade.nonneg,
    mul_le_mul_of_nonneg_left sum_le width_pos.le,
    mul_le_mul_of_nonneg_left sig (Nat.cast_nonneg (α := ℝ) n)]

end Assembly
end OAI.NumberTheory.ShaFiniteness
