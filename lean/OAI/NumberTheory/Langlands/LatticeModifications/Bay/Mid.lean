module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import Mathlib.Tactic.Linarith

/-!
Midpoint displacement bound via clipping. Used toward arithmetic
pressure convexity in link depth, `ct:bounds` in paper 4.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α]

/-- A strictly lowerable offer has right-continuous pressure. -/
theorem small_step {z : α} (x : α) (boost : ∃ w t, 0 < t ∧ z = lower t w)
    {ε : ℝ} (h : ε < gap z x) : ∃ r : ℝ, 0 < r ∧ ε < gap (lower r z) x := by
  obtain ⟨w,t,ht,rfl⟩ := boost
  let D := (gap (lower t w) x - gap w x)/t
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ ε - gap (lower t w) x < D * r := by
    rcases lt_or_ge D 0 with hD | hD
    · have p := div_pos (sub_pos.mpr h) (neg_pos.mpr hD)
      obtain ⟨r,pr,hr⟩ := exists_between p
      exact ⟨r,pr,by linarith [(lt_div_iff₀ (neg_pos.mpr hD)).mp hr]⟩
    · exact ⟨1,one_pos,by linarith⟩
  have q := (convexOn_gap_lower w x).slope_mono_adjacent
    Set.self_mem_Ici (Set.mem_Ici.mpr (add_nonneg hr.le ht.le)) ht (lt_add_of_pos_left _ hr)
  rw [lower_zero, lower_add hr.le ht.le, sub_zero, add_sub_cancel_right,
    le_div_iff₀ hr] at q
  exact ⟨r,hr,(sub_lt_sub_iff_right _).mp (hr'.trans_le q)⟩

/-- Suppose the midpoint offer `z` satisfies a chord inequality with endpoints
`x` and `y`: for each depth shift `s≥0`, lowering `z` by `s` yields an offer
within the hull of `x` and `y` lowered by `2*s`. Then it satisfies the corresponding
midpoint inequality on displacement length measured from `x`.
We need two mild finiteness conditions on `z`:
it can be lowered far enough to enter `x`, and it can be raised a little. -/
theorem mid_gap {x y z : α} (chord : ∀ s : ℝ, 0 ≤ s →
      lower s z ≤ lower (2*s) y ⊔ x)
    (finite : ∃ t, lower t z ≤ x) (boost : ∃ w t, 0 < t ∧ z = lower t w) :
    2 * gap z x ≤ gap y x := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := small_step x boost (show gap y x - gap z x < gap z x by linarith)
  -- Iterate the strict failure on an arithmetic progression.
  have bad (n : ℕ) : gap (lower (2 * (n * r)) y) x <
      gap (lower (n * r) z) x + gap (lower (n * r + r) z) x := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, lower_zero, zero_add]; linarith
    | succ n ih =>
      let s : ℝ := n * r
      have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hr.le
      -- The drop for z from s to s+2r is at most that for y from 2s to 2s+2r.
      have g := clip_mono_left (chord s hs) x (2*r)
      rw [clip_sup_self, clip, clip,
          ← lower_add (by linarith) hs, ← lower_add (by linarith) (by linarith),
          show 2*r+s = s+r+r by ring, show 2*r+2*s = 2*(s+r) by ring] at g
      rw [Nat.cast_succ, add_mul, one_mul]
      dsimp [s] at g
      linarith
  obtain ⟨t,ht⟩ := finite
  obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
  rw [div_lt_iff₀ hr] at hn
  have b := bad n
  rw [gap_eq_zero.mpr ((lower_anti hn.le z).trans ht),
      gap_eq_zero.mpr ((lower_anti (show t ≤ n * r + r by linarith) z).trans ht), add_zero] at b
  exact (gap_nonneg ..).not_gt b

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
