module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Base

/-!
# Shifting a chord in the finite wire space
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable (A : Arena) {X : Type}

private theorem shifts (x y : A X) (u v : ℝ) :
    dist (A.shift x u) (A.shift y v) ^ 2 =
      dist x y ^ 2 + 2 * (u-v) * (A.length x - A.length y) + (u-v)^2 * width X := by
  rw [← A.dist_shift_shift _ _ (-v)]
  simpa [sub_eq_add_neg] using A.dist_shift_sq x y (u-v)

theorem chord_shift (x y : A X) (u v : ℝ) (t : I) :
    chord (A.shift x u) (A.shift y v) t =
      A.shift (chord x y t) ((1 - t : ℝ) * u + t * v) := by
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_left]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_right]
    exact le_of_eq (by ring)
