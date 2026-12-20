module

public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Coefficients of Frobenius powers

The coefficient of degree `j` in a `p ^ n`-th power vanishes unless
`p ^ n ∣ j`. In divisible degrees it is the corresponding power
of the coefficient of degree `j / p ^ n`.
-/

public section

namespace OAI.RingTheory.PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

lemma coeff_char_pow_iterate (n j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p ^ n) = if p ^ n ∣ j then (coeff (j / p ^ n) f) ^ p ^ n else 0 := by
  have hp := expChar_ne_zero R p
  have e : map (iterateFrobenius R p n) (expand (p ^ n) (pow_ne_zero n hp) f) = f ^ p ^ n :=
    MvPowerSeries.map_iterateFrobenius_expand p hp f n
  rw [← e, coeff_map, coeff_expand]
  split
  · rw [iterateFrobenius_def]
  · rw [map_zero]

lemma coeff_char_pow_iterate_mul (n j : ℕ) (f : PowerSeries R) :
    coeff (p ^ n * j) (f ^ p ^ n) = (coeff j f) ^ p ^ n := by
  rw [coeff_char_pow_iterate, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos (expChar_pos R p) n)]

lemma coeff_char_pow (j : ℕ) (f : PowerSeries R) :
    coeff j (f ^ p) = if p ∣ j then (coeff (j / p) f) ^ p else 0 := by
  simpa only [pow_one] using coeff_char_pow_iterate p 1 j f

lemma coeff_char_pow_mul (j : ℕ) (f : PowerSeries R) :
    coeff (p * j) (f ^ p) = (coeff j f) ^ p := by
  simpa only [pow_one] using coeff_char_pow_iterate_mul p 1 j f

end OAI.RingTheory.PowerSeries
