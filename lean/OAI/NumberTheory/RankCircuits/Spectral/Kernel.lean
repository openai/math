module

public import Mathlib.Algebra.BigOperators.Field
public import OAI.NumberTheory.RankCircuits.EC.Bichar
public import OAI.NumberTheory.RankCircuits.Spectral.Spectrum
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC Finset

variable {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]
    (χ : Bichar G K)

/-- The kernel at displacement `z`, for spectral multiplier `u`. -/
def kern (u : G → K) (z : G) : K :=
  (∑ p, χ z p * u p) / Fintype.card G

theorem abs_chi (v : AbsoluteValue K ℝ) (x y : G) : v (χ x y) = 1 := by
  rw [← pow_left_inj₀ (v.nonneg _) zero_le_one (Fintype.card_ne_zero (α := G)),
    ← map_pow, ← χ.nsmul_left]
  simp

theorem abs_sum_le (v : AbsoluteValue K ℝ) {I : Type*} (s : Finset I) (f : I → K) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (v.add_le ..).trans (add_le_add le_rfl ih)

theorem kern_arch (v : AbsoluteValue K ℝ) (hv : ∀ n : ℕ, v n = n)
    {u : G → K} {b} (hu : ∀ p, v (u p) ≤ b) (z) : v (kern χ u z) ≤ b := by
  rw [kern, map_div₀, hv, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  refine (abs_sum_le ..).trans ?_
  simp_rw [map_mul, abs_chi, one_mul]
  calc
    _ ≤ ∑ _p : G, b := sum_le_sum fun p _ => hu p
    _ = _ := by simp [mul_comm]

variable [CharZero K]

theorem kern_fin (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {u : G → K} {b} (hu : ∀ p, v (u p) ≤ b) (z) : v (Fintype.card G * kern χ u z) ≤ b := by
  rw [kern, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun p _ => ?_)
  rw [map_mul, abs_chi, one_mul]
  exact hu p

variable {χ} (hp : χ.Perfect)
include hp

theorem kern_inv (u : G → K) (p) : ∑ z, kern χ u z * χ p z = u p := by
  classical
  simp_rw [kern, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  have a (z q) : χ z q * u q * χ p z = χ p z * χ z q * u q := by ac_rfl
  simp_rw [a, ← sum_mul, hp.orthogonal]
  simp [Nat.cast_ne_zero.mpr Fintype.card_pos.ne']

omit [CharZero K] in
theorem kern_shift (u : G → K) (z x : G) :
    kern χ (fun p => χ p z * u p) x = kern χ u (x - z) := by
  unfold kern
  simp_rw [χ.sub_left, div_eq_mul_inv, ← hp.swap _ z, mul_assoc]

theorem kern_char [DecidableEq G] (z x) :
    kern χ (fun p => χ p z) x = if x = z then 1 else 0 := by
  rw [kern, hp.orthogonal]
  split
  · exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  · exact zero_div _

theorem kern_mul (u v : G → K) (z) :
    kern χ (fun p => u p * v p) z =
      ∑ x, kern χ u x * kern χ v (z - x) := by
  calc
    _ = (∑ p, χ z p * ((∑ x, kern χ u x * χ p x) * v p)) / Fintype.card G := by
      simp_rw [kern_inv hp]; rfl
    _ = ∑ x, kern χ u x * kern χ (fun p => χ p x * v p) z := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [kern.eq_1 _ (fun p => χ p x * v p), ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by simp_rw [kern_shift hp]

end OAI.NumberTheory.RankCircuits.Spectral
