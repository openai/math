module

public import OAI.NumberTheory.Langlands.DepthFlat
public import OAI.NumberTheory.Langlands.Length.Sec

import Mathlib.Tactic.Linarith

/-!
# Maximal flatness defect

The defect is maximal at half width. It bounds deviation from
linear prefix length and hence its vanishing characterizes flatness.
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open Depths

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.Balanced]
variable {X : C} {d t : ℝ}

omit [ℓ.Balanced] in
theorem crooked_nonpos_arg (hx : Killed d X) (ht : t ≤ 0) : ℓ.crooked d X t = 0 := by
  rw [crooked, h_nonpos ℓ ht, zero_add,
      h_killed ℓ (hx.mono (by linarith : d ≤ d - t)), sub_self]

theorem crooked_le_half (hx : Killed d X) (t : ℝ) :
    ℓ.crooked d X t ≤ ℓ.crooked d X (d / 2) := by
  have H (u : ℝ) (hu : u ≤ d / 2) :
      ℓ.crooked d X u ≤ ℓ.crooked d X (d / 2) := by
    rcases le_total u 0 with hz|hz
    · rw [ℓ.crooked_nonpos_arg hx hz]
      exact ℓ.crooked_nonneg hx _
    · rw [crooked, crooked, show d - d / 2 = d / 2 by ring]
      linarith only [ℓ.h_mid X hz hu (b := d - u) (by ring)]
  rcases le_total t (d / 2) with h|h
  · exact H _ h
  · rw [← crooked_sub]
    exact H _ (by linarith)

theorem linear_le_h (hx : Killed d X) (ht : 0 ≤ t) (htd : t ≤ d) :
    ℓ X / d * t ≤ ℓ.h X t := by
  simpa only [sec, h_zero, sub_zero, zero_add, h_killed ℓ hx] using
    ℓ.h_chord X le_rfl ht htd

omit [ℓ.Balanced] in
private theorem mul_max (hx : Killed d X) : max d 0 * (ℓ X / d) = ℓ X := by
  rcases le_or_gt d 0 with hd|hd
  · rw [max_eq_right hd, zero_mul, ← ℓ.h_killed hx, ℓ.h_nonpos hd]
  · rw [max_eq_left hd.le, mul_div_cancel₀ _ hd.ne']

theorem h_le_linear_add_crooked (hx : Killed d X) (ht : 0 ≤ t) (htd : t ≤ d) :
    ℓ.h X t ≤ ℓ X / d * t + ℓ.crooked d X t := by
  have h := mul_max ℓ hx
  rw [max_eq_left (ht.trans htd)] at h
  rw [crooked]
  linarith only [h, ℓ.linear_le_h hx (sub_nonneg.mpr htd) (sub_le_self _ ht)]

theorem flat_iff_crooked (hx : Killed d X) :
    ℓ.Flat d X ↔ ℓ.crooked d X (d / 2) = 0 := by
  refine ⟨fun h => h.crooked_zero _, fun h => ⟨hx, ℓ X / d, fun t => ?_⟩⟩
  rcases le_total d t with ht|ht
  · rw [ℓ.h_killed (hx.mono ht), min_eq_right ht, mul_max ℓ hx]
  rw [min_eq_left ht]
  rcases le_total t 0 with h0|h0
  · rw [ℓ.h_nonpos h0, max_eq_right h0, zero_mul]
  · rw [max_eq_left h0, mul_comm]
    apply le_antisymm _ (ℓ.linear_le_h hx h0 ht)
    linarith only [h, ℓ.h_le_linear_add_crooked hx h0 ht, ℓ.crooked_le_half hx t]

end OAI.NumberTheory.Langlands.Length
